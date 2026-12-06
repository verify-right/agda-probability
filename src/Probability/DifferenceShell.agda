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

-- A positive count carries a computable witness. This theorem uses the
-- finite-count elimination already used by the finite-set interface.
open import Probability.Finite using (count-present)
open import Data.Bool.Base using (T; true; false)
open import Relation.Nullary.Decidable using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (trans; sym)
open import Data.List.Relation.Unary.Any using (Any)
open import Data.Nat.Base using (suc)

private
  predicate : ∀ {n} → Vector n → ℕ → Vector n → _
  predicate u w a = (weight a ≡ᵇ w) ∧ (weight (λ i → u i xor a i) ≡ᵇ w)

  decide : ∀ b → Relation.Nullary.Decidable.Dec (T b)
  decide true = yes _
  decide false = no (λ ())

  decided : ∀ b → does (decide b) ≡ b
  decided true = refl
  decided false = refl

open import Probability.FixedWeight using (count-cong)

witness : ∀ {n} (u : Vector n) w k → pairs u w ≡ suc k →
  Any (λ a → T (predicate u w a)) (vectors n)
witness u w k positive = count-present (λ a → decide (predicate u w a)) (vectors _)
  (trans (count-cong (λ a → decided (predicate u w a)) (vectors _)) positive)

open import Probability.FixedWeight using (common)
open import Probability.WordMoments using (xor-weight)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (cong; cong₂)

-- Equal weights split the difference support evenly between the words.
balanced : ∀ {n} (u a : Vector n) w → weight a ≡ w →
  weight (λ i → u i xor a i) ≡ w → weight u ≡ 2 * common u a
balanced u a w aw bw = N.+-cancelʳ-≡ w (weight u) (2 * common u a)
  (trans (sym (trans (xor-weight u a) (cong (weight u +_) aw)))
    (trans (cong (_+ 2 * common u a) bw) (N.+-comm w (2 * common u a))))
