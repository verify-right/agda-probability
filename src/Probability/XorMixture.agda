{-# OPTIONS --safe --without-K #-}
-- A fresh uniform shell may be XORed with an arbitrary finite weighted law.
module Probability.XorMixture where

open import Data.Bool.Base using (_∧_; _xor_; if_then_else_)
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≡ᵇ_)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; cong)
open import Probability.FixedWeight using (Vector; vectors; weight; zeros; count; choose; upto; total; total-cong)
open import Probability.XorKernel using (xor-kernel)

-- W is an arbitrary nonnegative, unnormalized law on xs. Every listed
-- input is paired with all weight-b words, which expresses independence of
-- the fresh shell without imposing a law on the preceding input.
weighted-kernel : ∀ {n} (xs : List (Vector n)) (W : Vector n → ℕ) b z →
  total (λ A → W A * count (λ v → (weight v ≡ᵇ b) ∧
    (weight (λ i → A i xor v i) ≡ᵇ z)) (vectors n)) xs
  ≡ total (λ A → W A * upto (λ j →
    if weight A + b ≡ᵇ z + 2 * j
    then choose (weight A) j * choose (zeros A) (b ∸ j) else 0) b) xs
weighted-kernel xs W b z = total-cong (λ A → cong (W A *_) (xor-kernel A b z)) xs

-- Among all pairs of two-bit words where the second has weight one,
-- exactly two XOR to zero.
example : total (λ A → count (λ v → (weight v ≡ᵇ 1) ∧
  (weight (λ i → A i xor v i) ≡ᵇ 0)) (vectors 2)) (vectors 2) ≡ 2
example = Relation.Binary.PropositionalEquality.refl
