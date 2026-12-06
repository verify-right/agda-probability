{-# OPTIONS --safe --without-K #-}
-- Three labels, four answers, label x accepts only answer 0 (a = 1).
-- The strategy queries label 0, then label 1 (whatever the answer),
-- then outputs label 2. Of the 4³ = 64 tapes, 16 + 12 + 9 = 37 give a
-- fresh accepting label (1 − (3/4)³ = 37/64), within the bound
-- (depth + 1)·a·4² = 48 of `RandomOracle.search-bound`.
module Probability.RandomOracleExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (allFin; [])
open import Data.Nat.Base using (_≤_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

accept : Fin 3 → Fin 4 → _
accept x y = does (y ≟ zero)

open import Probability.RandomOracle (_≟_ {3}) (allFin 4) accept 1

strategy : Strategy
strategy = query zero (λ y → query (suc zero) (λ _ → done (suc (suc zero))))

exact : fresh-hits 3 [] strategy ≡ 37
exact = refl

two : depth strategy ≡ 2
two = refl
