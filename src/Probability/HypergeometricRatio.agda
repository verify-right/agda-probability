{-# OPTIONS --safe --without-K #-}
-- Adjacent ratios of hypergeometric masses.
--
-- Fix a set of K marked coordinates among K + M, and draw a uniform set of
-- w coordinates. The number of draws with exactly k marked coordinates is
--   mass K M w k = C(K, k)·C(M, w − k)          (0 for k > w),
-- by `Probability.FixedWeight.hypergeometric` (`mass-count`). Consecutive
-- masses satisfy, for w ≤ M,
--   mass (k+1) · (k+1)(M − w + k + 1) = mass k · (K − k)(w − k)   (`ratio`),
-- with the left factor written as suc (q k) for a natural number q k, the
-- form used by `Certificate.RatioNormalization` (agda-math). The proof is
-- `Probability.FixedWeight.adjacent` applied to both binomials.
-- Reference: Feller, An Introduction to Probability Theory and Its
-- Applications, Vol. I, 3rd ed., §II.6 (hypergeometric distribution).
module Probability.HypergeometricRatio where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (choose; adjacent; Vector; weight; zeros; count; Event; vectors; hypergeometric)

-- co M w k = C(M, w − k) for k ≤ w, and 0 for k > w.
co : ℕ → ℕ → ℕ → ℕ
co M w zero = choose M w
co M zero (suc k) = 0
co M (suc w) (suc k) = co M w k

co-+ : ∀ M k l → co M (k + l) k ≡ choose M l
co-+ M zero l = refl
co-+ M (suc k) l = co-+ M k l

co-above : ∀ M w k → w < k → co M w k ≡ 0
co-above M zero (suc k) _ = refl
co-above M (suc w) (suc k) (s≤s w<k) = co-above M w k w<k

mass : ℕ → ℕ → ℕ → ℕ → ℕ
mass K M w k = choose K k * co M w k

private
  -- C(M, j + 1)·(j + 1) and C(M, j)·(M − j) with j = w − k − 1.
  co-ratio : ∀ M w k → co M w (suc k) * (M ∸ (w ∸ suc k)) ≡ co M w k * (w ∸ k)
  co-ratio M zero k = sym (trans (cong (co M zero k *_) (NP.0∸n≡0 k)) (NP.*-zeroʳ (co M zero k)))
  co-ratio M (suc w) zero = trans (NP.*-comm (choose M w) (M ∸ w))
    (trans (sym (adjacent M w)) (NP.*-comm (suc w) (choose M (suc w))))
  co-ratio M (suc w) (suc k) = co-ratio M w k

-- The positive factor M − w + k + 1, written so that it is visibly a successor.
gap : ℕ → ℕ → ℕ → ℕ
gap M w k = suc (M ∸ suc (w ∸ suc k))

-- Numerator and denominator of the ratio mass (k+1) / mass k.
p : ℕ → ℕ → ℕ → ℕ
p K w k = (K ∸ k) * (w ∸ k)

q : ℕ → ℕ → ℕ → ℕ
q M w k = M ∸ suc (w ∸ suc k) + k * gap M w k

private
  gap-exact : ∀ M w k → w ≤ M → k < w → M ∸ (w ∸ suc k) ≡ gap M w k
  gap-exact M (suc w) k w≤M (s≤s k≤w) = NP.∸-suc (NP.≤-trans (s≤s (NP.m∸n≤m w k)) w≤M)

ratio : ∀ K M w k → w ≤ M → mass K M w (suc k) * suc (q M w k) ≡ mass K M w k * p K w k
ratio K M w k w≤M with NP.<-≤-connex k w
... | inj₁ k<w = begin
  (choose K (suc k) * co M w (suc k)) * (suc k * gap M w k)
    ≡⟨ cong (λ g → (choose K (suc k) * co M w (suc k)) * (suc k * g)) (sym (gap-exact M w k w≤M k<w)) ⟩
  (choose K (suc k) * co M w (suc k)) * (suc k * (M ∸ (w ∸ suc k)))
    ≡⟨ swap (choose K (suc k)) (co M w (suc k)) (suc k) (M ∸ (w ∸ suc k)) ⟩
  (suc k * choose K (suc k)) * (co M w (suc k) * (M ∸ (w ∸ suc k)))
    ≡⟨ cong₂ _*_ (adjacent K k) (co-ratio M w k) ⟩
  ((K ∸ k) * choose K k) * (co M w k * (w ∸ k))
    ≡⟨ swap′ (K ∸ k) (choose K k) (co M w k) (w ∸ k) ⟩
  (choose K k * co M w k) * ((K ∸ k) * (w ∸ k)) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  swap : ∀ a b c d → (a * b) * (c * d) ≡ (c * a) * (b * d)
  swap = solve-∀
  swap′ : ∀ a b c d → (a * b) * (c * d) ≡ (b * c) * (a * d)
  swap′ = solve-∀
... | inj₂ w≤k = trans (cong (λ x → choose K (suc k) * x * suc (q M w k)) (co-above M w (suc k) (s≤s w≤k)))
  (trans (cong (_* suc (q M w k)) (NP.*-zeroʳ (choose K (suc k))))
    (sym (trans (cong (λ x → mass K M w k * ((K ∸ k) * x)) (NP.m≤n⇒m∸n≡0 w≤k))
      (trans (cong (mass K M w k *_) (NP.*-zeroʳ (K ∸ k))) (NP.*-zeroʳ (mass K M w k))))))
  where import Relation.Binary.PropositionalEquality

-- The masses count weight-(k + l) vectors meeting A in k coordinates.
mass-count : ∀ {n} (A : Vector n) k l →
  count (Event A (k + l) k) (vectors n) ≡ mass (weight A) (zeros A) (k + l) k
mass-count A k l = trans (hypergeometric A k l) (cong (choose (weight A) k *_) (sym (co-+ (zeros A) k l)))
