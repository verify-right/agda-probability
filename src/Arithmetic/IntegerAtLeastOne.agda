{-# OPTIONS --safe --without-K #-}
-- Integers that are at least 1: closed under products (`1≤*`) and non-negative (`0≤1`).
module Arithmetic.IntegerAtLeastOne where

open import Data.Nat.Base using (z≤n)
open import Data.Integer.Base using (0ℤ; _*_; _≤_; +_; +≤+; nonNegative)
import Data.Integer.Properties as ℤ
open import Relation.Binary.PropositionalEquality using (sym)

1≤* : ∀ {x y} → + 1 ≤ x → + 1 ≤ y → + 1 ≤ x * y
1≤* {x} {y} px py =
  ℤ.≤-trans py (ℤ.≤-trans (ℤ.≤-reflexive (sym (ℤ.*-identityˡ y)))
    (ℤ.*-monoʳ-≤-nonNeg y {{nonNegative (ℤ.≤-trans (+≤+ z≤n) py)}} px))

0≤1 : ∀ {x} → + 1 ≤ x → 0ℤ ≤ x
0≤1 p = ℤ.≤-trans (+≤+ z≤n) p
