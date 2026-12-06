{-# OPTIONS --safe --without-K #-}
-- Ordered pairs of weight-w binary words with prescribed difference u.
-- The first word a determines the second uniquely as u xor a.
-- Specialization of the fixed-weight XOR kernel to equal input weights.
-- Related to Lemma 3 of https://eprint.iacr.org/2025/648.
module Probability.DifferenceShell where

open import Data.Bool.Base using (_xor_; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≡ᵇ_)
open import Data.Fin.Base using (toℕ)
open import Data.Nat.Base using (_<ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; weight; zeros; vectors; count; choose; upto)
open import Probability.XorKernel using (xor-kernel)

pairs : ∀ {n} → Vector n → ℕ → ℕ
pairs u w = count (λ a → (weight a ≡ᵇ w) ∧ (weight (λ i → u i xor a i) ≡ᵇ w)) (vectors _)

exact-count : ∀ {n} (u : Vector n) w → pairs u w ≡
  upto (λ j → if weight u + w ≡ᵇ w + 2 * j then choose (weight u) j * choose (zeros u) (w ∸ j) else 0) w
exact-count u w = xor-kernel u w w

module Example where
  two : Vector 5
  two i = toℕ i <ᵇ 2

  six-pairs : pairs two 2 ≡ 6
  six-pairs = refl
