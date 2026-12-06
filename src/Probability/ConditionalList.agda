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

-- A uniform occurrence in a nonempty list has the expected event count.
uniform-count : ∀ {A : Set} (x : A) (xs : List A) (event : A → Bool) →
  R.Pr (R.weights (R.uniform (length xs))) (λ i → event (lookup (x ∷ xs) i)) Q.* R.ofℕ (suc (length xs)) ≡
  R.ofℕ (FW.count event (x ∷ xs))
uniform-count x xs event = trans
  (cong (Q._* q) (R.uniform-Pr (length xs) (λ i → event (lookup (x ∷ xs) i))))
  (trans (reorder u (R.ofℕ (R.count (λ i → event (lookup (x ∷ xs) i)))) q)
    (trans (cong (R.ofℕ (R.count (λ i → event (lookup (x ∷ xs) i))) Q.*_) (QP.*-inverseˡ q {{q-nz}}))
      (trans (QP.*-identityʳ _) (cong R.ofℕ (count-lookup event (x ∷ xs))))))
  where
  import Data.Rational.Properties as QP
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  q = R.ofℕ (suc (length xs))
  q-nz = QP.pos⇒nonZero q {{R.ofℕ-suc-positive (length xs)}}
  u = Q.1/_ q {{q-nz}}
  reorder : ∀ a b c → (a Q.* b) Q.* c ≡ b Q.* (a Q.* c)
  reorder = solve-∀
