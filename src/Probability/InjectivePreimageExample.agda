{-# OPTIONS --safe --without-K #-}
-- x ↦ x + 1 on Fin 3 → Fin 4 is injective, so at most #{b : b ≥ 2} = 2
-- inputs have an image of at least 2; exactly 2 do (x = 1, 2).
module Probability.InjectivePreimageExample where

open import Probability.Finite using (fin)
open import Probability.FixedWeight using (count)
open import Probability.InjectivePreimage
open import Data.Bool.Base using (true; _∧_)
open import Data.Fin.Base as F using (Fin; toℕ)
import Data.Fin.Properties as FP
open import Data.Nat.Base using (_≤_; _≤ᵇ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

large : Fin 4 → _
large b = 2 ≤ᵇ toℕ b

bound : count (λ a → true ∧ large (F.suc a)) (Probability.Finite.Finite.elements (fin 3))
      ≤ count large (Probability.Finite.Finite.elements (fin 4))
bound = preimage-bound (fin 3) (fin 4) F.suc (λ _ → true) (λ _ _ → FP.suc-injective) large
  where import Probability.Finite

exact : count (λ a → true ∧ large (F.suc a)) (Probability.Finite.Finite.elements (fin 3)) ≡ 2
exact = refl
  where import Probability.Finite
