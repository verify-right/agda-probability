{-# OPTIONS --safe --without-K #-}
-- Counting binary words by a bound on their Hamming weight.
module Probability.WeightShells where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤ᵇ_; _≡ᵇ_)
open import Data.Bool.Base using (not; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; vectors; count; count-split; count-cong; fixed-weight-count; choose; upto)

zero-weight : ∀ m → (m ≤ᵇ 0) ≡ (m ≡ᵇ 0)
zero-weight zero = refl
zero-weight (suc m) = refl

lower : ∀ m k → ((m ≤ᵇ k) ∧ (m ≤ᵇ suc k)) ≡ (m ≤ᵇ k)
lower zero k = refl
lower (suc m) zero = refl
lower (suc zero) (suc k) = refl
lower (suc (suc m)) (suc k) = lower (suc m) k

upper : ∀ m k → (not (m ≤ᵇ k) ∧ (m ≤ᵇ suc k)) ≡ (m ≡ᵇ suc k)
upper zero k = refl
upper (suc zero) zero = refl
upper (suc (suc m)) zero = refl
upper (suc zero) (suc k) = refl
upper (suc (suc m)) (suc k) = upper (suc m) k

-- The bounded-weight shell is a disjoint union of exact-weight shells.
bounded-count : ∀ n k → count (λ v → weight v ≤ᵇ k) (vectors n) ≡ upto (choose n) k
bounded-count n zero = trans (count-cong (λ v → zero-weight (weight v)) (vectors n)) (fixed-weight-count n 0)
bounded-count n (suc k) = trans (count-split (λ v → weight v ≤ᵇ k) (λ v → weight v ≤ᵇ suc k) (vectors n))
  (trans (cong₂ _+_ (count-cong (λ v → lower (weight v) k) (vectors n))
    (count-cong (λ v → upper (weight v) k) (vectors n)))
    (cong₂ _+_ (bounded-count n k) (fixed-weight-count n (suc k))))

open import Data.Bool.Base using (if_then_else_)
open import Data.Vec.Base using (lookup)
open import Probability.FixedWeight using (count-total; weight-cong)
open import Probability.Finite using (Finite; bool; vectors≡)
open import Probability.WordEnumeration using (sum-words)

-- The same count for the duplicate-free list-vector enumeration.
vector-bounded-count : ∀ n k →
  count (λ v → weight (lookup v) ≤ᵇ k) (Finite.elements (vectors≡ bool n)) ≡ upto (choose n) k
vector-bounded-count n k = trans (count-total _ (Finite.elements (vectors≡ bool n)))
  (trans (sum-words n (λ x → if weight x ≤ᵇ k then 1 else 0)
    (λ eq → cong (λ z → if z ≤ᵇ k then 1 else 0) (weight-cong eq)))
    (trans (sym (count-total _ (vectors n))) (bounded-count n k)))

example : count (λ v → weight (lookup v) ≤ᵇ 1) (Finite.elements (vectors≡ bool 3)) ≡ 4
example = vector-bounded-count 3 1
