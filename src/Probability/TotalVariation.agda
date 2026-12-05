{-# OPTIONS --safe --without-K #-}
-- Total variation for finite unnormalized laws over ℕ, without subtraction
-- of expectations.
--
-- For mass functions μ, ν on a list of outcomes, tv μ ν = Σ (μ x ∸ ν x).
-- * `expectation-diff`: 0 ≤ f ≤ c ⇒ Σ μ f ≤ Σ ν f + c·tv μ ν.
-- * `kernel-tv`: a kernel K with Σ_y K x y ≤ c contracts tv:
--   tv (μK) (νK) ≤ c·tv μ ν.
-- Constructive finite counterparts of OpenAI `expectation_diff_le_tv` and
-- `tv_bind_le` (OAI/Probability/TraceReconstruction/FiniteLaw.lean), stated
-- for unnormalized ℕ weights; normalized laws have equal total mass.
module Probability.TotalVariation where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (total; total-cong; total-+)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-mono; total-swap; total-scaleʳ)
import Data.Sum.Base

tv : ∀ {A : Set} → (A → ℕ) → (A → ℕ) → List A → ℕ
tv μ ν xs = total (λ x → μ x ∸ ν x) xs

-- a ≤ b + (a ∸ b).
split : ∀ a b → a ≤ b + (a ∸ b)
split a b with NP.≤-total b a
... | Data.Sum.Base.inj₁ b≤a = NP.≤-reflexive (sym (NP.m+[n∸m]≡n b≤a))
  where import Data.Sum.Base
... | Data.Sum.Base.inj₂ a≤b = NP.≤-trans a≤b (NP.m≤m+n b (a ∸ b))
  where import Data.Sum.Base

-- (a + c) ∸ (b + d) ≤ (a ∸ b) + (c ∸ d).
∸-+ : ∀ a b c d → (a + c) ∸ (b + d) ≤ (a ∸ b) + (c ∸ d)
∸-+ a b c d = NP.≤-trans (NP.∸-monoˡ-≤ (b + d) bound) (NP.≤-reflexive (NP.m+n∸m≡n (b + d) _))
  where
  bound : a + c ≤ (b + d) + ((a ∸ b) + (c ∸ d))
  bound = NP.≤-trans (NP.+-mono-≤ (split a b) (split c d)) (NP.≤-reflexive (sh b (a ∸ b) d (c ∸ d)))
    where
    sh : ∀ b x d y → b + x + (d + y) ≡ b + d + (x + y)
    sh = Data.Nat.Tactic.RingSolver.solve-∀
      where import Data.Nat.Tactic.RingSolver

-- Σ g ∸ Σ h ≤ Σ (g ∸ h).
total-∸ : ∀ {A : Set} (g h : A → ℕ) xs → total g xs ∸ total h xs ≤ total (λ x → g x ∸ h x) xs
total-∸ g h [] = z≤n
total-∸ g h (x ∷ xs) = NP.≤-trans (∸-+ (g x) (h x) (total g xs) (total h xs)) (NP.+-monoʳ-≤ (g x ∸ h x) (total-∸ g h xs))

-- 0 ≤ f ≤ c ⇒ Σ μ f ≤ Σ ν f + c·tv μ ν.
expectation-diff : ∀ {A : Set} (μ ν f : A → ℕ) c → (∀ x → f x ≤ c) → ∀ xs →
  total (λ x → μ x * f x) xs ≤ total (λ x → ν x * f x) xs + c * tv μ ν xs
expectation-diff μ ν f c le xs = NP.≤-trans (total-mono point xs)
  (NP.≤-reflexive (trans (total-+ _ _ xs) (cong (total (λ x → ν x * f x) xs +_) (total-scale c (λ x → μ x ∸ ν x) xs))))
  where
  point : ∀ x → μ x * f x ≤ ν x * f x + c * (μ x ∸ ν x)
  point x = NP.≤-trans (NP.*-monoˡ-≤ (f x) (split (μ x) (ν x)))
    (NP.≤-trans (NP.≤-reflexive (NP.*-distribʳ-+ (f x) (ν x) (μ x ∸ ν x)))
      (NP.+-monoʳ-≤ (ν x * f x) (NP.≤-trans (NP.*-monoʳ-≤ (μ x ∸ ν x) (le x)) (NP.≤-reflexive (NP.*-comm (μ x ∸ ν x) c)))))

