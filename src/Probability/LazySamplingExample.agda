{-# OPTIONS --safe --without-K #-}
-- Querying the same point twice: the lazy run reuses the first answer,
-- so with table H = suc both runs output H 0 + H 0 = 2.
module Probability.LazySamplingExample where

open import Data.Nat.Base using (ℕ; suc; _+_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.List.Base using ([])
open import Probability.LazySampling {Y = ℕ} NP._≟_

twice : Strategy
twice = query 0 (λ a → query 0 (λ b → done (a + b)))

lazy-twice : lazy suc [] twice ≡ 2
lazy-twice = refl

eager-twice : eager suc twice ≡ 2
eager-twice = refl
