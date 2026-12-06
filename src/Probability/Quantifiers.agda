{-# OPTIONS --safe --without-K #-}
-- Averages and maxima of a failure probability p(k, m) over keys k and
-- messages m, for finite uniform keys and messages (lists ks, ms).
-- Masses are natural numbers (probability = mass / common total). Then
--   E_k E_m p ≤ max_m E_k p ≤ E_k max_m p,
-- stated without division as
--   Σ_k Σ_m p ≤ |ms| · max_m Σ_k p           (`average≤max-average`),
--   max_m Σ_k p ≤ Σ_k max_m p                (`max-average≤average-max`).
-- Neither inequality is an equality in general (`strict₁`, `strict₂`).
-- The HQC v5.1 correctness parameter (Definition 6.2.1, Theorem 6.4;
-- Hofheinz, Hövelmanns and Kiltz, TCC 2017) is the largest, E_k max_m p;
-- a random-message failure rate (KEM correctness) is the smallest.
module Probability.Quantifiers where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _⊔_; z≤n; _≡ᵇ_)
open import Data.Bool.Base using (if_then_else_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length; upTo)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (total)
open import Probability.Finite using (total-mono; total-swap)

max : ∀ {A : Set} → (A → ℕ) → List A → ℕ
max f [] = 0
max f (x ∷ xs) = f x ⊔ max f xs

private
  total-le-max : ∀ {A : Set} (f : A → ℕ) xs → total f xs ≤ length xs * max f xs
  total-le-max f [] = z≤n
  total-le-max f (x ∷ xs) = NP.+-mono-≤ (NP.m≤m⊔n (f x) (max f xs))
    (NP.≤-trans (total-le-max f xs) (NP.*-monoʳ-≤ (length xs) (NP.m≤n⊔m (f x) (max f xs))))

  max-mono : ∀ {A : Set} {f g : A → ℕ} → (∀ x → f x ≤ g x) → ∀ xs → max f xs ≤ max g xs
  max-mono h [] = z≤n
  max-mono h (x ∷ xs) = NP.⊔-mono-≤ (h x) (max-mono h xs)

  max-total : ∀ {A B : Set} (p : A → B → ℕ) ks ms → max (λ m → total (λ k → p k m) ks) ms ≤ total (λ k → max (p k) ms) ks
  max-total p ks [] = NP.≤-reflexive (Relation.Binary.PropositionalEquality.sym (Probability.Finite.total-zero ks))
    where import Relation.Binary.PropositionalEquality; import Probability.Finite
  max-total p ks (m ∷ ms) = NP.⊔-lub (total-mono (λ k → NP.m≤m⊔n (p k m) (max (p k) ms)) ks)
    (NP.≤-trans (max-total p ks ms) (total-mono (λ k → NP.m≤n⊔m (p k m) (max (p k) ms)) ks))

module _ {K M : Set} (p : K → M → ℕ) (ks : List K) (ms : List M) where
  average≤max-average : total (λ k → total (p k) ms) ks ≤ length ms * max (λ m → total (λ k → p k m) ks) ms
  average≤max-average = NP.≤-trans (NP.≤-reflexive (total-swap p ks ms)) (total-le-max _ ms)

  max-average≤average-max : max (λ m → total (λ k → p k m) ks) ms ≤ total (λ k → max (p k) ms) ks
  max-average≤average-max = max-total p ks ms

-- Keys and messages {0, 1}.
private
  diagonal first : ℕ → ℕ → ℕ
  diagonal k m = if k ≡ᵇ m then 1 else 0
  first k m = if m ≡ᵇ 0 then 1 else 0

-- p = [m = 0]: E_k E_m p = 1/2 < max_m E_k p = 1 (masses 2 < 2·2).
strict₁ : total (λ k → total (first k) (upTo 2)) (upTo 2) ≡ 2
strict₁ = refl

strict₁′ : 2 * max (λ m → total (λ k → first k m) (upTo 2)) (upTo 2) ≡ 4
strict₁′ = refl

-- p = [k = m]: max_m E_k p = 1/2 < E_k max_m p = 1 (masses 1 < 2).
strict₂ : max (λ m → total (λ k → diagonal k m) (upTo 2)) (upTo 2) ≡ 1
strict₂ = refl

strict₂′ : total (λ k → max (diagonal k) (upTo 2)) (upTo 2) ≡ 2
strict₂′ = refl
