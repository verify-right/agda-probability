{-# OPTIONS --safe --without-K #-}
-- Conditional probability and conditional expectation over a finite
-- partition, for rational weights. Conditioning on B requires an explicit
-- proof that Pr[B] ≠ 0 (an instance argument).
module Probability.Conditional where

open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; _∧_)
import Data.Bool.Properties as BP
open import Data.Rational.Base as ℚ using (ℚ; NonZero; 1/_)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.Rational
open import Probability.Joint semiring

-- The block {i : part i = k} of a partition.
block : ∀ {n K} → (Fin n → Fin K) → Fin K → Fin n → Bool
block part k i = does (part i ≟ k)

------------------------------------------------------------------------
-- Conditional probability.

-- Pr[A | B] = Pr[A ∧ B] / Pr[B].
given : ∀ {n} (w : Weights n) (A B : Fin n → Bool) → .{{NonZero (Pr w B)}} → ℚ
given w A B = Pr w (λ i → A i ∧ B i) ℚ.* 1/ Pr w B

-- Pr[A | B]·Pr[B] = Pr[A ∧ B].
given-mul : ∀ {n} (w : Weights n) A B .{{_ : NonZero (Pr w B)}} → given w A B ℚ.* Pr w B ≡ Pr w (λ i → A i ∧ B i)
given-mul w A B = trans (QP.*-assoc (Pr w (λ i → A i ∧ B i)) (1/ Pr w B) (Pr w B)) (trans (cong (Pr w (λ i → A i ∧ B i) ℚ.*_) (QP.*-inverseˡ (Pr w B))) (QP.*-identityʳ _))

-- Bayes: Pr[A | B]·Pr[B] = Pr[B | A]·Pr[A].
bayes : ∀ {n} (w : Weights n) A B .{{_ : NonZero (Pr w A)}} .{{_ : NonZero (Pr w B)}} →
  given w A B ℚ.* Pr w B ≡ given w B A ℚ.* Pr w A
bayes {n} w A B = trans (given-mul w A B) (trans (E-cong {n} {w} {w} (λ _ → refl) (λ i → cong indicator (BP.∧-comm (A i) (B i))))
  (sym (given-mul w B A)))

-- Law of total probability: Pr[A] = Σₖ Pr[A | Bₖ]·Pr[Bₖ] when every
-- block has nonzero mass.
total-probability-given : ∀ {n K} (w : Weights n) (A : Fin n → Bool) (part : Fin n → Fin K) →
  (nz : ∀ k → NonZero (Pr w (block part k))) →
  Pr w A ≡ sum (λ k → given w A (block part k) {{nz k}} ℚ.* Pr w (block part k))
total-probability-given {K = K} w A part nz = trans (total-probability w A part)
  (sum-cong-≋ {K} (λ k → sym (given-mul w A (block part k) {{nz k}})))

------------------------------------------------------------------------
-- Conditional expectation over a finite partition.

-- E[f | Bₖ] = E[f·[Bₖ]] / Pr[Bₖ].
expect-given : ∀ {n K} (w : Weights n) (f : Fin n → ℚ) (part : Fin n → Fin K) k → .{{NonZero (Pr w (block part k))}} → ℚ
expect-given w f part k = E w (λ i → f i ℚ.* indicator (block part k i)) ℚ.* 1/ Pr w (block part k)

expect-given-mul : ∀ {n K} (w : Weights n) f (part : Fin n → Fin K) k .{{_ : NonZero (Pr w (block part k))}} →
  expect-given w f part k ℚ.* Pr w (block part k) ≡ E w (λ i → f i ℚ.* indicator (block part k i))
expect-given-mul w f part k = trans (QP.*-assoc (E w (λ i → f i ℚ.* indicator (block part k i))) (1/ Pr w (block part k)) (Pr w (block part k)))
  (trans (cong (E w (λ i → f i ℚ.* indicator (block part k i)) ℚ.*_) (QP.*-inverseˡ (Pr w (block part k)))) (QP.*-identityʳ _))

-- Tower property: E[f] = Σₖ E[f | Bₖ]·Pr[Bₖ].
tower : ∀ {n K} (w : Weights n) (f : Fin n → ℚ) (part : Fin n → Fin K) →
  (nz : ∀ k → NonZero (Pr w (block part k))) →
  E w f ≡ sum (λ k → expect-given w f part k {{nz k}} ℚ.* Pr w (block part k))
tower {K = K} w f part nz = trans (total-expectation w f part)
  (sum-cong-≋ {K} (λ k → sym (expect-given-mul w f part k {{nz k}})))
