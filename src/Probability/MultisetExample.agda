{-# OPTIONS --safe --without-K #-}
-- Two enumerations of Fin 3 in different orders give equal totals.
module Probability.MultisetExample where

open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; allFin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (total)
open import Probability.Multiset {A = Fin 3} _≟_

shuffled : List (Fin 3)
shuffled = suc (suc zero) ∷ zero ∷ suc zero ∷ []

once : ∀ a → mult a (allFin 3) ≡ 1
once zero = refl
once (suc zero) = refl
once (suc (suc zero)) = refl

once′ : ∀ a → mult a shuffled ≡ 1
once′ zero = refl
once′ (suc zero) = refl
once′ (suc (suc zero)) = refl

squares : total (λ i → toℕ i * toℕ i) (allFin 3) ≡ total (λ i → toℕ i * toℕ i) shuffled
squares = enumeration (λ i → toℕ i * toℕ i) (allFin 3) shuffled once once′
