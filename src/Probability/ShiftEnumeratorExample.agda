{-# OPTIONS --safe --without-K #-}
-- ℤ/7, shift by h = 3: π(j) = 3j is a permutation (inverse 5j) with
-- π(j + 1) = π(j) + 3, so the shift-3 enumerator equals the cyclic one
-- (`relabel`). With T(a, b) = 2^[b]·3^[a ∧ b] both are computed directly.
module Probability.ShiftEnumeratorExample where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base using (ℕ; _*_; _+_)
open import Data.Nat.DivMod using (_mod_)
open import Data.Fin.Base using (Fin; toℕ; zero; suc)
open import Data.Fin.Permutation using (Permutation; permutation)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.ShiftEnumerator

T : Bool → Bool → ℕ
T a b = (if b then 2 else 1) * (if a ∧ b then 3 else 1)

scale : ℕ → Fin 7 → Fin 7
scale c j = (c * toℕ j) mod 7

shift : ℕ → Fin 7 → Fin 7
shift h j = (toℕ j + h) mod 7

π : Permutation 7 7
π = permutation (scale 3) (scale 5) inv inv′
  where
  inv : ∀ j → scale 3 (scale 5 j) ≡ j
  inv zero = refl
  inv (suc zero) = refl
  inv (suc (suc zero)) = refl
  inv (suc (suc (suc zero))) = refl
  inv (suc (suc (suc (suc zero)))) = refl
  inv (suc (suc (suc (suc (suc zero))))) = refl
  inv (suc (suc (suc (suc (suc (suc zero)))))) = refl
  inv′ : ∀ j → scale 5 (scale 3 j) ≡ j
  inv′ zero = refl
  inv′ (suc zero) = refl
  inv′ (suc (suc zero)) = refl
  inv′ (suc (suc (suc zero))) = refl
  inv′ (suc (suc (suc (suc zero)))) = refl
  inv′ (suc (suc (suc (suc (suc zero))))) = refl
  inv′ (suc (suc (suc (suc (suc (suc zero)))))) = refl

conj : Conjugates T π (shift 1) (shift 3)
conj zero = refl
conj (suc zero) = refl
conj (suc (suc zero)) = refl
conj (suc (suc (suc zero))) = refl
conj (suc (suc (suc (suc zero)))) = refl
conj (suc (suc (suc (suc (suc zero))))) = refl
conj (suc (suc (suc (suc (suc (suc zero)))))) = refl

same : enumerator T (shift 3) ≡ enumerator T (shift 1)
same = relabel T π (shift 1) (shift 3) conj

value : enumerator T (shift 1) ≡ enumerator T (shift 3)
value = refl
