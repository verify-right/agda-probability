{-# OPTIONS --safe --without-K #-}
-- Projection along a section of a homomorphism maps uniform to uniform
-- on the kernel.
--
-- Let λ : V → W be a homomorphism of finite abelian groups (setoids) and
-- s : W → V a section of λ up to ≈ (λ(s a) ≈ a; s need not be additive).
-- For P(v) = v − s(λ v) and every g respecting ≈,
--   Σ_{v∈V} g(P v) = |W| · Σ_{v∈V} [λ v ≈ 0]·g(v)        (`projection-law`).
-- So uniform v gives uniform P v on ker λ. This is the counting form of
-- the decomposition V ≅ ker λ × W, v ↦ (P v, λ v).
-- Proof: g(P v) = Σ_a [λ v ≈ a]·g(v − s a) (`Finite.pick`); exchange the
-- sums; translating by s a maps the fibre λ⁻¹(a) onto ker λ
-- (`AffineUniform.translate`).
open import Level using (0ℓ)
open import Algebra.Bundles using (AbelianGroup)
open import Probability.Finite using (Finite)
module Probability.SplitProjection {ℓv ℓw} (V : AbelianGroup 0ℓ ℓv) (FV : Finite (AbelianGroup.setoid V))
  (W : AbelianGroup 0ℓ ℓw) (FW : Finite (AbelianGroup.setoid W))
  (λ′ : AbelianGroup.Carrier V → AbelianGroup.Carrier W)
  (λ-cong : ∀ {x y} → AbelianGroup._≈_ V x y → AbelianGroup._≈_ W (λ′ x) (λ′ y))
  (λ-hom : ∀ x y → AbelianGroup._≈_ W (λ′ (AbelianGroup._∙_ V x y)) (AbelianGroup._∙_ W (λ′ x) (λ′ y)))
  (sec : AbelianGroup.Carrier W → AbelianGroup.Carrier V)
  (sec-cong : ∀ {a b} → AbelianGroup._≈_ W a b → AbelianGroup._≈_ V (sec a) (sec b))
  (section : ∀ a → AbelianGroup._≈_ W (λ′ (sec a)) a) where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Bool.Base using (if_then_else_; true; false)
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.Group
import Probability.AffineUniform
open import Probability.Finite using (same-does; total-swap; total-scaleʳ; total-one)

private
  module V = AbelianGroup V
  module W = AbelianGroup W
  module FV = Finite FV
  module FW = Finite FW
  module WP = Algebra.Properties.Group W.group
  module T = Probability.AffineUniform V.group V.group FV FV

-- [x ≈ y] as 0/1.
is : W.Carrier → W.Carrier → ℕ
is x y = if does (x FW.≟ y) then 1 else 0

project : V.Carrier → V.Carrier
project v = v V.∙ V._⁻¹ (sec (λ′ v))

private
  gate : ∀ b {x y} → x ≡ y → (if b then 1 else 0) * x ≡ (if b then y else 0)
  gate true P.refl = NP.*-identityˡ _
  gate false _ = P.refl

  -- The fibre over a, shifted back by s a.
  shifted : (V.Carrier → ℕ) → W.Carrier → V.Carrier → ℕ
  shifted g a v = if does (λ′ v FW.≟ a) then g (v V.∙ V._⁻¹ (sec a)) else 0

  -- λ(s a ∙ v) ≈ a iff λ v ≈ 0.
  shift-does : ∀ a v → does (λ′ v FW.≟ W.ε) ≡ does (λ′ (sec a V.∙ v) FW.≟ a)
  shift-does a v = same-does
    (λ z → W.trans (λ-hom (sec a) v) (W.trans (W.∙-cong (section a) z) (W.identityʳ a)))
    (λ e → WP.identityʳ-unique (λ′ (sec a)) (λ′ v)
      (W.trans (W.sym (λ-hom (sec a) v)) (W.trans e (W.sym (section a)))))
    (λ′ v FW.≟ W.ε) (λ′ (sec a V.∙ v) FW.≟ a)

  unshift : ∀ a v → (sec a V.∙ v) V.∙ V._⁻¹ (sec a) V.≈ v
  unshift a v = V.trans (V.∙-cong (V.comm (sec a) v) V.refl)
    (V.trans (V.assoc v (sec a) (V._⁻¹ (sec a))) (V.trans (V.∙-cong V.refl (V.inverseʳ (sec a))) (V.identityʳ v)))

  fibre-term : ∀ g → FV.Respects g → ∀ a → FV.sum (shifted g a) ≡ FV.sum (λ v → is (λ′ v) W.ε * g v)
  fibre-term g resp a = P.sym (P.trans
    (FV.sum-cong (λ v → P.trans (P.cong (λ b → (if b then 1 else 0) * g v) (shift-does a v))
      (gate (does (λ′ (sec a V.∙ v) FW.≟ a)) (resp (V.sym (unshift a v))))))
    (T.translate (sec a) (shifted g a)
      (λ {x} {y} e → P.cong₂ (λ b z → if b then z else 0)
        (same-does (λ z → W.trans (λ-cong (V.sym e)) z) (λ z → W.trans (λ-cong e) z) (λ′ x FW.≟ a) (λ′ y FW.≟ a))
        (resp (V.∙-cong e V.refl)))))

projection-law : ∀ (g : V.Carrier → ℕ) → FV.Respects g →
  FV.sum (λ v → g (project v)) ≡ FW.size * FV.sum (λ v → is (λ′ v) W.ε * g v)
projection-law g resp =
  P.trans (FV.sum-cong (λ v → P.sym (FW.pick (h v) (h-resp v) (λ′ v))))
    (P.trans (total-swap (λ v a → shifted g a v) FV.elements FW.elements)
      (P.trans (FW.sum-cong (fibre-term g resp))
        (P.trans (FW.sum-cong (λ _ → P.sym (NP.*-identityˡ c)))
          (P.trans (total-scaleʳ c (λ _ → 1) FW.elements) (P.cong (_* c) (total-one FW.elements))))))
  where
  c = FV.sum (λ v → is (λ′ v) W.ε * g v)
  h : V.Carrier → W.Carrier → ℕ
  h v a = g (v V.∙ V._⁻¹ (sec a))
  h-resp : ∀ v → FW.Respects (h v)
  h-resp v e = resp (V.∙-cong V.refl (V.⁻¹-cong (sec-cong e)))
