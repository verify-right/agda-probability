{-# OPTIONS --safe --without-K #-}
-- Uniformity of affine maps x ↦ c·f(x) between finite groups.
--
-- Let f : G → H be a surjective homomorphism of finite groups and c ∈ H.
--   * `translate`: y ↦ c·y permutes H, so Σ_y g(c·y) = Σ_y g(y).
--   * `Affine.affine-uniform`: Σ_x g(c·f(x)) = |ker f|·Σ_y g(y); for x
--     uniform on G, c·f(x) is uniform on H.
--   * `Affine.translation-invariant`: the law of c·f(x) does not depend
--     on c.
--   * `Affine.kernel-size`: |ker f|·|H| = |G|, and `kernel-nonempty`:
--     1 ≤ |ker f|; hence |H| ≤ |G|.
-- These reuse the equal-fibre theorem
-- `Probability.FiniteGroupHomomorphism.Hom.uniform-pushforward`. Without
-- surjectivity, `Hom.fibre-image` still gives equal fibres over the image
-- of f, so c·f(x) is uniform on the coset c·f(G), which may be a proper
-- subset of H.
open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Probability.Finite using (Finite)
module Probability.AffineUniform {ℓ ℓ′} (G : Group 0ℓ ℓ) (H : Group 0ℓ ℓ′)
  (FG : Finite (Group.setoid G)) (FH : Finite (Group.setoid H)) where

open import Data.Nat.Base using (ℕ; suc; _*_; _≤_; s≤s; z≤n)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (Σ)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Data.Nat.Properties as NP
import Algebra.Properties.Group as GroupProperties
open import Probability.Finite using (module Map)
open import Probability.FixedWeight using (count)
import Probability.FiniteGroupHomomorphism G H FG FH as Homomorphism

private
  module G = Group G
  module H = Group H
  module FG = Finite FG
  module FH = Finite FH
  module HP = GroupProperties H

-- Left translation preserves sums over H.
translate : ∀ c g → FH.Respects g → FH.sum (λ y → g (c H.∙ y)) ≡ FH.sum g
translate c = T.preserves refl
  where module T = Map.Injective FH FH (c H.∙_) (H.∙-cong H.refl) (λ {y} {y′} e → HP.∙-cancelˡ c y y′ e)

module Affine (f : G.Carrier → H.Carrier)
  (f-cong : ∀ {x y} → x G.≈ y → f x H.≈ f y)
  (hom : ∀ x y → f (x G.∙ y) H.≈ (f x H.∙ f y))
  (onto : ∀ y → Σ G.Carrier (λ x → f x H.≈ y)) where

  open Homomorphism.Hom f f-cong hom public using (module F; fibre-surjective; uniform-pushforward)

  -- Σ_x g(c·f(x)) = |ker f|·Σ_y g(y).
  affine-uniform : ∀ c g → FH.Respects g → FG.sum (λ x → g (c H.∙ f x)) ≡ F.fibre H.ε * FH.sum g
  affine-uniform c g resp =
    trans (uniform-pushforward onto (λ y → g (c H.∙ y)) (λ e → resp (H.∙-cong H.refl e)))
          (cong (F.fibre H.ε *_) (translate c g resp))

  translation-invariant : ∀ c c′ g → FH.Respects g →
    FG.sum (λ x → g (c H.∙ f x)) ≡ FG.sum (λ x → g (c′ H.∙ f x))
  translation-invariant c c′ g resp = trans (affine-uniform c g resp) (sym (affine-uniform c′ g resp))

  -- |ker f|·|H| = |G|.
  kernel-size : F.fibre H.ε * FH.size ≡ FG.size
  kernel-size = sym (trans (sym FG.sum-one)
    (trans (uniform-pushforward onto (λ _ → 1) (λ _ → refl)) (cong (F.fibre H.ε *_) FH.sum-one)))

  private
    identity : f G.ε H.≈ H.ε
    identity = HP.∙-cancelʳ (f G.ε) (f G.ε) H.ε
      (H.trans (H.sym (hom G.ε G.ε)) (H.trans (f-cong (G.identityˡ G.ε)) (H.sym (H.identityˡ (f G.ε)))))

    hit : ∀ xs → Any (G.ε G.≈_) xs → 1 ≤ count (λ x → does (f x FH.≟ H.ε)) xs
    hit (x ∷ xs) i with f x FH.≟ H.ε | i
    ... | yes _ | _ = s≤s z≤n
    ... | no ¬e | here e = Data.Empty.⊥-elim (¬e (H.trans (f-cong (G.sym e)) identity))
      where import Data.Empty
    ... | no _ | there j = hit xs j

  -- The identity lies in the kernel.
  kernel-nonempty : 1 ≤ F.fibre H.ε
  kernel-nonempty = hit FG.elements (FG.listed G.ε)

  -- Hence |H| ≤ |G|.
  size-bound : FH.size ≤ FG.size
  size-bound = NP.≤-trans (NP.≤-reflexive (sym (NP.*-identityˡ FH.size)))
    (NP.≤-trans (NP.*-monoˡ-≤ FH.size kernel-nonempty) (NP.≤-reflexive kernel-size))
