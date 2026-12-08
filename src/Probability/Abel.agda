{-# OPTIONS --safe --without-K #-}
-- Finite summation by parts over integers. Each list entry contains a signed
-- weight and its observable value. The final observable is extended by zero.
module Probability.Abel where

open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

first : List (ℤ × ℤ) → ℤ
first [] = + 0
first ((_ , b) ∷ xs) = b

weighted : List (ℤ × ℤ) → ℤ
weighted [] = + 0
weighted ((a , b) ∷ xs) = a * b + weighted xs

-- The accumulated signed weight is updated before taking each difference.
parts : ℤ → List (ℤ × ℤ) → ℤ
parts p [] = + 0
parts p ((a , b) ∷ xs) = (p + a) * (b - first xs) + parts (p + a) xs

private
  step : ∀ p a b c w → (p + a) * (b - c) + (w + (p + a) * c) ≡ (a * b + w) + p * b
  step = solve-∀

-- A nonzero initial accumulator contributes p times the first value.
parts-invariant : ∀ p xs → parts p xs ≡ weighted xs + p * first xs
parts-invariant p [] = sym (trans (cong (λ z → + 0 + z) (ZP.*-zeroʳ p)) (ZP.+-identityʳ (+ 0)))
parts-invariant p ((a , b) ∷ xs) =
  trans (cong (λ z → (p + a) * (b - first xs) + z) (parts-invariant (p + a) xs))
        (step p a b (first xs) (weighted xs))

summation-by-parts : ∀ xs → weighted xs ≡ parts (+ 0) xs
summation-by-parts xs = sym (trans (parts-invariant (+ 0) xs) (zero-term (weighted xs) (first xs)))
  where
  zero-term : ∀ w b → w + + 0 * b ≡ w
  zero-term = solve-∀

open import Data.Integer.Base using (_≤_; +≤+; nonNegative)
open import Data.Nat.Base using (z≤n)
open import Data.Unit.Base using (⊤)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (subst)

-- Every updated prefix is nonnegative, and values decrease to zero.
Conditions : ℤ → List (ℤ × ℤ) → Set
Conditions p [] = ⊤
Conditions p ((a , b) ∷ xs) =
  (+ 0 ≤ p + a) × ((+ 0 ≤ b - first xs) × Conditions (p + a) xs)

private
  product-nonnegative : ∀ {a b} → + 0 ≤ a → + 0 ≤ b → + 0 ≤ a * b
  product-nonnegative {a} {b} pa pb =
    subst (λ z → z ≤ a * b) (ZP.*-zeroʳ a)
      (ZP.*-monoˡ-≤-nonNeg a {{nonNegative pa}} pb)

parts-nonnegative : ∀ p xs → Conditions p xs → + 0 ≤ parts p xs
parts-nonnegative p [] _ = +≤+ z≤n
parts-nonnegative p ((a , b) ∷ xs) (pre , dec , rest) =
  subst (λ z → z ≤ (p + a) * (b - first xs) + parts (p + a) xs)
    (ZP.+-identityˡ (+ 0))
    (ZP.+-mono-≤ (product-nonnegative pre dec) (parts-nonnegative (p + a) xs rest))

-- A nonnegative prefix discrepancy transfers the expectation inequality.
weighted-nonnegative : ∀ xs → Conditions (+ 0) xs → + 0 ≤ weighted xs
weighted-nonnegative xs ok = subst (λ z → + 0 ≤ z) (sym (summation-by-parts xs)) (parts-nonnegative (+ 0) xs ok)

example : weighted ((+ 2 , + 3) ∷ (+ 1 , + 1) ∷ []) ≡ + 7
example = refl

-- Input entries are (left mass, right mass, observable).
Samples : Set
Samples = List ((ℤ × ℤ) × ℤ)

left-expectation right-expectation : Samples → ℤ
left-expectation [] = + 0
left-expectation (((p , q) , f) ∷ xs) = p * f + left-expectation xs
right-expectation [] = + 0
right-expectation (((p , q) , f) ∷ xs) = q * f + right-expectation xs

discrepancy : Samples → List (ℤ × ℤ)
discrepancy [] = []
discrepancy (((p , q) , f) ∷ xs) = (p - q , f) ∷ discrepancy xs

private
  difference-step : ∀ p q f l r → (p * f + l) - (q * f + r) ≡ (p - q) * f + (l - r)
  difference-step = solve-∀

-- Difference of unnormalized expectations is a signed weighted sum.
expectation-difference : ∀ xs → left-expectation xs - right-expectation xs ≡ weighted (discrepancy xs)
expectation-difference [] = refl
expectation-difference (((p , q) , f) ∷ xs) =
  trans (difference-step p q f (left-expectation xs) (right-expectation xs))
    (cong (λ z → (p - q) * f + z) (expectation-difference xs))

-- Nonnegative prefix discrepancies transfer the order of expectations for
-- observables decreasing to a nonnegative final value.
expectation-transfer : ∀ xs → Conditions (+ 0) (discrepancy xs) →
  right-expectation xs ≤ left-expectation xs
expectation-transfer xs ok = ZP.0≤i-j⇒j≤i
  (subst (λ z → + 0 ≤ z) (sym (expectation-difference xs))
    (weighted-nonnegative (discrepancy xs) ok))
