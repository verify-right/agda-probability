{-# OPTIONS --safe --without-K #-}
-- Translation laws for finite abelian groups V and W and a homomorphism
-- λ : V → W. Sums count an enumerated setoid and tests respect its equality.
--
-- `image-shift`: offsets differing by λd have the same finite test sums.
-- `fibre-simulation`: Σ_m [λm = 0] g(b + m)
--                   = Σ_q [λq = λb] g(q).
-- `reconstruction`: (λm, b + m) and (λq − λb, q) have equal sums
-- under uniform m and q. It uses no section or conditional division.
-- `Projection.projection-law`: a section of λ yields uniform kernel masks.
--
-- Direct migration from SmallWood.MaskingSimulation. Related protocol
-- results: Feneuil–Rivain, Theorem 8, https://eprint.iacr.org/2025/1085;
-- Feneuil–Provin–Rivain, Theorems 4–5, https://eprint.iacr.org/2026/2880.
open import Level using (0ℓ)
open import Algebra.Bundles using (AbelianGroup)
open import Probability.Finite using (Finite)
module Probability.MaskingSimulation {ℓv} (V : AbelianGroup 0ℓ ℓv) (FV : Finite (AbelianGroup.setoid V)) where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
import Algebra.Properties.Group
import Probability.AffineUniform
import Probability.SplitProjection
import Probability.Finite

private
  module V = AbelianGroup V
  module FV = Finite FV
  module T = Probability.AffineUniform V.group V.group FV FV

-- Σ_M real(M) = Σ_Q sim(Q) when real(M) = sim(B + M).
translation-simulation : ∀ B (real sim : V.Carrier → ℕ) → FV.Respects sim →
  (∀ M → real M ≡ sim (B V.∙ M)) → FV.sum real ≡ FV.sum sim
translation-simulation B real sim resp same = P.trans (FV.sum-cong same) (T.translate B sim resp)

module Linear {ℓw} (W : AbelianGroup 0ℓ ℓw) (FW : Finite (AbelianGroup.setoid W))
  (λ′ : V.Carrier → AbelianGroup.Carrier W)
  (λ-cong : ∀ {x y} → x V.≈ y → AbelianGroup._≈_ W (λ′ x) (λ′ y))
  (λ-hom : ∀ x y → AbelianGroup._≈_ W (λ′ (x V.∙ y)) (AbelianGroup._∙_ W (λ′ x) (λ′ y))) where

  private
    module W = AbelianGroup W
    module FW = Finite FW
    module WP = Algebra.Properties.Group W.group

  -- Offsets differing by an image element give the same observed law.
  image-shift : ∀ c d (g : W.Carrier → ℕ) → FW.Respects g →
    FV.sum (λ m → g ((c W.∙ λ′ d) W.∙ λ′ m)) ≡
    FV.sum (λ m → g (c W.∙ λ′ m))
  image-shift c d g resp = translation-simulation d _ (λ x → g (c W.∙ λ′ x))
    (λ e → resp (W.∙-cong W.refl (λ-cong e)))
    (λ m → resp (W.trans (W.assoc c (λ′ d) (λ′ m))
      (W.∙-cong W.refl (W.sym (λ-hom d m)))))

  -- [x = y] as 0/1.
  is : W.Carrier → W.Carrier → ℕ
  is x y = if does (x FW.≟ y) then 1 else 0

  private
    is-cong : ∀ {x x′ y y′} → x W.≈ x′ → y W.≈ y′ → is x y ≡ is x′ y′
    is-cong {x} {x′} {y} {y′} ex ey = P.cong (λ b → if b then 1 else 0)
      (Probability.Finite.same-does (λ e → W.trans (W.sym ex) (W.trans e ey)) (λ e → W.trans ex (W.trans e (W.sym ey)))
        (x FW.≟ y) (x′ FW.≟ y′))

  -- Kernel masks give a uniform element of the public fibre.
  fibre-simulation : ∀ B (g : V.Carrier → ℕ) → FV.Respects g →
    FV.sum (λ M → is (λ′ M) W.ε * g (B V.∙ M)) ≡ FV.sum (λ Q → is (λ′ Q) (λ′ B) * g Q)
  fibre-simulation B g resp = translation-simulation B _ (λ Q → is (λ′ Q) (λ′ B) * g Q)
    (λ e → P.cong₂ _*_ (is-cong (λ-cong e) W.refl) (resp e))
    (λ M → P.cong (_* g (B V.∙ M)) (P.trans (is-shift M) P.refl))
    where
    -- λ(B + M) = λ(B) iff λ(M) = 0.
    is-shift : ∀ M → is (λ′ M) W.ε ≡ is (λ′ (B V.∙ M)) (λ′ B)
    is-shift M = P.cong (λ b → if b then 1 else 0) (Probability.Finite.same-does
      (λ z → W.trans (λ-hom B M) (W.trans (W.∙-cong W.refl z) (W.identityʳ (λ′ B))))
      (λ e → WP.identityʳ-unique (λ′ B) (λ′ M) (W.trans (W.sym (λ-hom B M)) e))
      (λ′ M FW.≟ W.ε) (λ′ (B V.∙ M) FW.≟ λ′ B))

  -- Whole-space masks: real (λ′M, B + M) versus reconstructed
  -- (λ′Q − λ′B, Q). For MPCS take W = F × F^E and λ′ = (λ, ev), so the
  -- first component carries both δ and M(E).
  reconstruction : ∀ B (test : W.Carrier → V.Carrier → ℕ) →
    (∀ {w w′ q q′} → w W.≈ w′ → q V.≈ q′ → test w q ≡ test w′ q′) →
    FV.sum (λ M → test (λ′ M) (B V.∙ M)) ≡ FV.sum (λ Q → test (λ′ Q W.∙ W._⁻¹ (λ′ B)) Q)
  reconstruction B test resp = translation-simulation B _ _
    (λ e → resp (W.∙-cong (λ-cong e) W.refl) e)
    (λ M → resp (W.sym recover) V.refl)
    where
    recover : ∀ {M} → λ′ (B V.∙ M) W.∙ W._⁻¹ (λ′ B) W.≈ λ′ M
    recover {M} = W.trans (W.∙-cong (W.trans (λ-hom B M) (W.comm (λ′ B) (λ′ M))) W.refl)
      (W.trans (W.assoc (λ′ M) (λ′ B) (W._⁻¹ (λ′ B))) (W.trans (W.∙-cong W.refl (W.inverseʳ (λ′ B))) (W.identityʳ (λ′ M))))

  -- Uniform M′ projected along a section of λ′ is uniform on ker λ′.
  module Projection = Probability.SplitProjection V FV W FW λ′ λ-cong λ-hom
