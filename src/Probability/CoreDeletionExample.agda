{-# OPTIONS --safe --without-K #-}
-- f(U) = |U| + 10·[7 ∈ U], η = 3. From {1, 7, 2} (f = 13) deleting 1
-- loses 1 < 3; in {7, 2} deleting 2 loses 1 < 3 (deleting 7 would lose
-- 11); the core {7} has marginal 11 ≥ 3, so it is certified.
module Probability.CoreDeletionExample where

open import Data.Nat.Base using (ℕ; _*_; _+_; _≡ᵇ_)
open import Data.Nat.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; length; any)
open import Data.Bool.Base using (if_then_else_; true)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

f : List ℕ → ℕ
f U = length U + (if any (_≡ᵇ 7) U then 10 else 0)

open import Probability.CoreDeletion _≟_ f 3

core-7 : prune 3 (1 ∷ 7 ∷ 2 ∷ []) ≡ 7 ∷ []
core-7 = refl

certified : is-core (7 ∷ []) ≡ true
certified = refl

