{-# OPTIONS --safe --without-K #-}
-- The number of elements of a list that satisfy a decidable predicate.
--
-- * `length-filter-++`: the count of a concatenation is the sum of the counts.
-- * `length-filter-map`: counting in `map f xs` is counting with the predicate P ∘ f.
-- * `length-filter-cong`: equivalent predicates have equal counts.
-- * `length-filter-none`: a predicate that never holds has count 0.
module Arithmetic.FilteredLength where

open import Data.Nat.Base using (suc; _+_)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length)
open import Data.Empty using (⊥-elim)
open import Level using (0ℓ)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

module _ {A : Set} where

  length-filter-++ : ∀ {P : Pred A 0ℓ} (P? : Decidable P) (xs ys : List A)
    → length (filter P? (xs ++ ys)) ≡ length (filter P? xs) + length (filter P? ys)
  length-filter-++ P? [] ys = refl
  length-filter-++ P? (x ∷ xs) ys with P? x
  ... | yes _ = cong suc (length-filter-++ P? xs ys)
  ... | no _  = length-filter-++ P? xs ys

  length-filter-map : ∀ {B : Set} {P : Pred B 0ℓ} (P? : Decidable P) (f : A → B) (xs : List A)
    → length (filter P? (map f xs)) ≡ length (filter (λ x → P? (f x)) xs)
  length-filter-map P? f [] = refl
  length-filter-map P? f (x ∷ xs) with P? (f x)
  ... | yes _ = cong suc (length-filter-map P? f xs)
  ... | no _  = length-filter-map P? f xs

  -- Equivalent predicates select lists of equal length.
  length-filter-cong : ∀ {P Q : Pred A 0ℓ} (P? : Decidable P) (Q? : Decidable Q)
    → (∀ x → P x → Q x) → (∀ x → Q x → P x) → ∀ xs
    → length (filter P? xs) ≡ length (filter Q? xs)
  length-filter-cong P? Q? pq qp [] = refl
  length-filter-cong P? Q? pq qp (x ∷ xs) with P? x | Q? x
  ... | yes _ | yes _ = cong suc (length-filter-cong P? Q? pq qp xs)
  ... | no _  | no _  = length-filter-cong P? Q? pq qp xs
  ... | yes p | no ¬q = ⊥-elim (¬q (pq x p))
  ... | no ¬p | yes q = ⊥-elim (¬p (qp x q))

  length-filter-none : ∀ {P : Pred A 0ℓ} (P? : Decidable P) → (∀ x → ¬ P x) → ∀ xs
    → length (filter P? xs) ≡ 0
  length-filter-none P? np [] = refl
  length-filter-none P? np (x ∷ xs) with P? x
  ... | yes p = ⊥-elim (np x p)
  ... | no _  = length-filter-none P? np xs
