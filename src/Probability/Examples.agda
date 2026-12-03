{-# OPTIONS --safe --without-K #-}
-- Exact finite probability, computed by refl.
module Probability.Examples where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; ½)
open import Data.Nat.Base using (_%_)
open import Data.Fin.Base using (fromℕ<)
open import Data.Product.Base using (_,′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational
open import Probability.Distance

-- A fair three-sided die: Pr[outcome ≠ 0] = 2/3.
die : Distribution 3
die = uniform 2

nonzero : Fin 3 → Bool
nonzero zero = false
nonzero (suc _) = true

die-nonzero : Pr (weights die) nonzero ≡ + 2 / 3
die-nonzero = refl

-- Parity of a uniform element of Fin 4 is a fair coin.
parity : Fin 4 → Fin 2
parity zero = zero
parity (suc zero) = suc zero
parity (suc (suc zero)) = zero
parity (suc (suc (suc zero))) = suc zero

coin : (weights (pushforward parity (uniform 3)) zero ,′ weights (pushforward parity (uniform 3)) (suc zero)) ≡ (½ ,′ ½)
coin = refl

-- SD(fair coin, point mass) = ½.
coin-vs-point : SD (weights (uniform 1)) (weights (point zero)) ≡ ½
coin-vs-point = refl

-- Two-step sampling: draw i uniformly from Fin 2, then draw from Fin 3
-- uniformly if i = 0 and from {0} if i = 1. E[outcome] = ½·1 + ½·0 = ½.
step : Matrix 2 3
step zero = weights (uniform 2)
step (suc zero) = weights (point zero)

value : Fin 3 → ℚ
value i = + toℕ i / 1

two-step : E (weights (uniform 1) >>= step) value ≡ ½
two-step = refl

------------------------------------------------------------------------
-- Fixed-weight vectors, by enumerating all 2⁶ vectors.

open import Probability.FixedWeight as FW using (vectors; Event; weight; common; choose) renaming (count to countList)
open import Data.Nat.Base using (_≡ᵇ_)
open import Data.Bool.Base using (_∧_)

-- A = 111000.
A₆ : FW.Vector 6
A₆ i = toℕ i Data.Nat.Base.<ᵇ 3
  where import Data.Nat.Base

-- Weight-3 vectors meeting A₆ in exactly j = 0, 1, 2, 3 positions:
-- C(3,j)·C(3,3−j) = 1, 9, 9, 1, out of C(6,3) = 20.
overlaps : (countList (Event A₆ 3 0) (vectors 6) ,′ countList (Event A₆ 3 1) (vectors 6) ,′
            countList (Event A₆ 3 2) (vectors 6) ,′ countList (Event A₆ 3 3) (vectors 6)) ≡ (1 ,′ 9 ,′ 9 ,′ 1)
overlaps = refl

weight-three : countList (λ v → weight v ≡ᵇ 3) (vectors 6) ≡ 20
weight-three = refl

-- An odd overlap occurs for 9 + 1 = 10 of the 20 vectors.
odd-overlaps : countList (λ v → (weight v ≡ᵇ 3) ∧ FW.odd (common A₆ v)) (vectors 6) ≡ 10
odd-overlaps = refl
