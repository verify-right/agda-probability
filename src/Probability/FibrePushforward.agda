{-# OPTIONS --safe --without-K #-}
-- Pushforward of the uniform law has fibre-counting weights.
--
-- For f : Fin (suc n) → Fin m and the uniform law U on Fin (suc n),
--   (f₊U)(j) = |f⁻¹(j)| / (n + 1)                          (`weight`).
-- Hence if every fibre has the same size k, f₊U is constant k/(n + 1)
-- (`constant-fibres`): it is the uniform law on Fin m when k·m = n + 1.
-- This is the counting form of "uniform pushforward through a regular
-- map". Finite group homomorphisms are treated in
-- `Probability.FiniteGroupHomomorphism`.
-- Direct migration from agda-math, commit 3cb31ad50931367433050c1efdc216088d499018.
-- Composition of pushforwards needs no new proof: it is
-- `Probability.Weights.bind-assoc` with deterministic kernels.
module Probability.FibrePushforward where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality
open import Data.Rational.Base as ℚ using (ℚ)
open import Probability.Rational

module _ {n m : ℕ} (f : Fin (suc n) → Fin m) where

  fibre : Fin m → Fin (suc n) → _
  fibre j i = does (f i ≟ j)

  weight : ∀ j → weights (pushforward f (uniform n)) j ≡ weights (uniform n) Data.Fin.Base.zero ℚ.* ofℕ (count (fibre j))
  weight j = trans (E-cong {suc n} {weights (uniform n)} {weights (uniform n)} (λ _ → refl) (λ i → I-decide (f i) j)) (uniform-Pr n (fibre j))
    where import Data.Fin.Base

  constant-fibres : ∀ k → (∀ j → count (fibre j) ≡ k) →
    ∀ j → weights (pushforward f (uniform n)) j ≡ weights (uniform n) Data.Fin.Base.zero ℚ.* ofℕ k
  constant-fibres k same j = trans (weight j) (cong (λ c → weights (uniform n) Data.Fin.Base.zero ℚ.* ofℕ c) (same j))
    where import Data.Fin.Base

-- A normalized constant distribution on a nonempty finite set is uniform.
module _ {m : ℕ} (d : Distribution (suc m)) where
  private
    import Data.Rational.Properties as QP
    open import Data.Rational.Base using (1ℚ)
    open import Data.Fin.Base using (zero)
    open import Data.Bool.Base using (true)

    mass-one : E {suc m} (λ _ → 1ℚ) (λ _ → 1ℚ) ≡ ofℕ (suc m)
    mass-one = trans (sum-cong-≋ {suc m} (λ _ → QP.*-identityˡ 1ℚ))
      (trans (sum-indicator {suc m} (λ _ → true)) (cong ofℕ (count-all (suc m))))

  constant-uniform : (∀ j → weights d j ≡ weights d zero) →
    ∀ j → weights d j ≡ weights (uniform m) j
  constant-uniform same j = trans (same j) (trans (sym (QP.*-identityʳ c))
    (trans (cong (c ℚ.*_) (sym (QP.*-inverseʳ size {{nz}})))
      (trans (sym (QP.*-assoc c size u))
        (trans (cong (ℚ._* u) total-c) (QP.*-identityˡ u)))))
    where
    size = ofℕ (suc m)
    nz = QP.pos⇒nonZero size {{ofℕ-suc-positive m}}
    u = weights (uniform m) zero
    c = weights d zero
    total-c : c ℚ.* size ≡ 1ℚ
    total-c = trans (sym (trans (E-constant {suc m} c (λ _ → 1ℚ)) (cong (c ℚ.*_) mass-one)))
      (trans (sym (E-cong {suc m} {weights d} {λ _ → c} {λ _ → 1ℚ} {λ _ → 1ℚ} same (λ _ → refl))) (normalized d))

module _ {n m : ℕ} (f : Fin (suc n) → Fin (suc m)) where
  uniform-pushforward : ∀ k → (∀ j → count (fibre f j) ≡ k) →
    ∀ j → weights (pushforward f (Probability.Rational.uniform n)) j ≡ weights (Probability.Rational.uniform m) j
  uniform-pushforward k same = constant-uniform (pushforward f (Probability.Rational.uniform n))
    (λ j → trans (constant-fibres f k same j) (sym (constant-fibres f k same Data.Fin.Base.zero)))
    where import Data.Fin.Base
