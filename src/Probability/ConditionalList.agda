{-# OPTIONS --safe --without-K #-}
-- Conditional probabilities on an explicitly enumerated finite sample space.
module Probability.ConditionalList where

open import Data.Nat.Base using (suc)
open import Data.List.Base as L using (List; []; _∷_; length; lookup)
open import Data.Bool.Base using (Bool; _∧_)
open import Data.Rational.Base as Q using (NonZero; _*_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym)
import Probability.Rational as R
import Probability.FixedWeight as FW
open import Probability.Conditional using (given; uniform-given-count)

-- Indexing a list with Fin visits each occurrence exactly once.
count-lookup : ∀ {A : Set} (p : A → Bool) (xs : List A) →
  R.count (λ i → p (lookup xs i)) ≡ FW.count p xs
count-lookup p [] = refl
count-lookup p (x ∷ xs) = cong (Data.Nat.Base._+_ (if p x then 1 else 0)) (count-lookup p xs)
  where open import Data.Bool.Base using (if_then_else_)

-- The list may contain repeated outcomes: counts are counts of occurrences.
given-count : ∀ {A : Set} (x : A) (xs : List A) (event condition : A → Bool) →
  .{{nz : NonZero (R.Pr (R.weights (R.uniform (length xs))) (λ i → condition (lookup (x ∷ xs) i)))}} →
  given (R.weights (R.uniform (length xs))) (λ i → event (lookup (x ∷ xs) i))
    (λ i → condition (lookup (x ∷ xs) i)) Q.* R.ofℕ (FW.count condition (x ∷ xs)) ≡
  R.ofℕ (FW.count (λ z → event z ∧ condition z) (x ∷ xs))
given-count x xs event condition {{nz}} = trans
  (cong (given (R.weights (R.uniform (length xs))) (λ i → event (lookup (x ∷ xs) i))
    (λ i → condition (lookup (x ∷ xs) i)) Q.*_) (sym (cong R.ofℕ (count-lookup condition (x ∷ xs)))))
  (trans (uniform-given-count (length xs) (λ i → event (lookup (x ∷ xs) i)) (λ i → condition (lookup (x ∷ xs) i)) {{nz}})
    (cong R.ofℕ (count-lookup (λ z → event z ∧ condition z) (x ∷ xs))))
