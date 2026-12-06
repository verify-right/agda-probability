{-# OPTIONS --safe --without-K #-}
-- Exact finite partition for a filtered parity bit.
-- Related: equation (3), https://eprint.iacr.org/2025/648.
module Probability.FilteredParity where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_)
open import Data.Rational.Base as Q using (ℚ; NonZero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.Rational using (Weights; indicator; Pr; E-cong; E-+)
open import Probability.Conditional using (given; given-mul)

-- A filtered output equals one in either of two disjoint cases.
partition : ∀ {n} (w : Weights n) (success noise : Fin n → Bool) →
  Pr w (λ i → success i xor noise i) ≡
  Pr w (λ i → success i ∧ not (noise i)) Q.+ Pr w (λ i → not (success i) ∧ noise i)
partition {n} w success noise = trans
  (E-cong {n} {w} {w} (λ _ → refl) (λ i → cases (success i) (noise i)))
  (E-+ w (λ i → indicator (success i ∧ not (noise i))) (λ i → indicator (not (success i) ∧ noise i)))
  where
  cases : ∀ a b → indicator (a xor b) ≡ indicator (a ∧ not b) Q.+ indicator (not a ∧ b)
  cases false false = refl
  cases false true = refl
  cases true false = refl
  cases true true = refl

-- This is the conditional form of the same identity. Both conditioning
-- events must have nonzero weight; no independence assumption is used.
conditional : ∀ {n} (w : Weights n) (success noise : Fin n → Bool) →
  .{{_ : NonZero (Pr w (λ i → not (noise i)))}} .{{_ : NonZero (Pr w noise)}} →
  Pr w (λ i → success i xor noise i) ≡
  given w success (λ i → not (noise i)) Q.* Pr w (λ i → not (noise i)) Q.+
  given w (λ i → not (success i)) noise Q.* Pr w noise
conditional w success noise = trans (partition w success noise)
  (cong₂ Q._+_ (sym (given-mul w success (λ i → not (noise i))))
    (sym (given-mul w (λ i → not (success i)) noise)))

-- Re-encoding the decoded bit gives the estimated channel error. The
-- decoder may be any function of the experiment's outcome.
residual-identity : ∀ plaintext channel-error decoded →
  ((plaintext xor channel-error) xor decoded) ≡
  ((plaintext xor decoded) xor channel-error)
residual-identity false false false = refl
residual-identity false false true = refl
residual-identity false true false = refl
residual-identity false true true = refl
residual-identity true false false = refl
residual-identity true false true = refl
residual-identity true true false = refl
residual-identity true true true = refl

-- The estimated error is one when a decoder failure meets a zero channel
-- error, or when decoder success meets a one channel error.
estimated-error : ∀ {n} (w : Weights n) (plaintext channel-error decoded : Fin n → Bool) →
  .{{_ : NonZero (Pr w (λ i → not (channel-error i)))}} .{{_ : NonZero (Pr w channel-error)}} →
  Pr w (λ i → (plaintext i xor channel-error i) xor decoded i) ≡
  given w (λ i → plaintext i xor decoded i) (λ i → not (channel-error i)) Q.* Pr w (λ i → not (channel-error i)) Q.+
  given w (λ i → not (plaintext i xor decoded i)) channel-error Q.* Pr w channel-error
estimated-error {n} w plaintext channel-error decoded = trans
  (E-cong {n} {w} {w} (λ _ → refl) (λ i → cong indicator (residual-identity (plaintext i) (channel-error i) (decoded i))))
  (conditional w (λ i → plaintext i xor decoded i) channel-error)

module Example where
  import Data.Fin.Base as F
  open import Probability.Rational using (weights; uniform)
  bit : Fin 2 → Bool
  bit F.zero = false
  bit (F.suc F.zero) = true
  opposite : Fin 2 → Bool
  opposite i = not (bit i)

  -- Perfect anticorrelation makes the XOR one for both equally likely states.
  output-one : Pr (weights (uniform 1)) (λ i → bit i xor opposite i) ≡ Q.1ℚ
  output-one = refl
  checked-partition = partition (weights (uniform 1)) bit opposite
  checked-estimate : ((true xor false) xor true) ≡ ((true xor true) xor false)
  checked-estimate = residual-identity true false true
