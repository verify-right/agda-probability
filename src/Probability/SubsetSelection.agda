{-# OPTIONS --safe --without-K #-}
-- Select a prescribed number of positions from a finite Boolean support.
module Probability.SubsetSelection where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; _≡ᵇ_)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∧_)
import Data.Bool.Properties as B
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; zeros; common; tail; weight-cong)
open import Probability.JointInclusion using (sub; sub-common)
import Probability.OverlapWitness as W

-- A successful Boolean subset test implies pointwise inclusion.
sub-sound : ∀ {n} (s u : Vector n) → sub s u ≡ true → ∀ i → s i ≡ true → u i ≡ true
sub-sound {suc n} s u h F.zero selected with s F.zero | u F.zero
... | true | true = refl
... | true | false with () ← h
... | false | _ with () ← selected
sub-sound {suc n} s u h (F.suc i) selected with s F.zero | u F.zero
... | true | true = sub-sound (tail s) (tail u) h i selected
... | true | false with () ← h
... | false | true = sub-sound (tail s) (tail u) h i selected
... | false | false = sub-sound (tail s) (tail u) h i selected

-- Every selected point can be chosen from u when the requested size fits.
select-contained : ∀ {n} (u : Vector n) a → a ≤ weight u →
  Σ (Vector n) (λ s → weight s ≡ a × (∀ i → s i ≡ true → u i ≡ true))
select-contained u a le = s , size , sub-sound s u good
  where
  chosen = W.select u a 0 le z≤n
  s = proj₁ chosen
  size : weight s ≡ a
  size = trans (proj₁ (proj₂ chosen)) (N.+-identityʳ a)
  overlap-eq : common s u ≡ weight s
  overlap-eq = trans (weight-cong (λ i → B.∧-comm (s i) (u i)))
    (trans (proj₂ (proj₂ chosen)) (sym size))
  eq-refl : ∀ n → (n ≡ᵇ n) ≡ true
  eq-refl zero = refl
  eq-refl (suc n) = eq-refl n
  good : sub s u ≡ true
  good = trans (sym (sub-common s u)) (trans (cong (_≡ᵇ weight s) overlap-eq) (eq-refl (weight s)))
