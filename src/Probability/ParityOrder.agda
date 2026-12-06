{-# OPTIONS --safe --without-K #-}
-- For normalized rational laws, increasing parity bias decreases the
-- probability of the corresponding Boolean event.
module Probability.ParityOrder where

open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Rational.Base using (_<_; _≤_; 1ℚ) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; trans; subst₂)
open import Data.Empty using (⊥-elim)
import Probability.Parity Q.+-*-commutativeRing as Sign
open import Probability.Rational using (Distribution; weights; normalized; E; Pr)

bias-increase→probability-decrease : ∀ {n m} (d : Distribution n) (e : Distribution m)
  (X : Fin n → Bool) (Y : Fin m → Bool) →
  E (weights d) (λ i → Sign.sign (X i)) < E (weights e) (λ i → Sign.sign (Y i)) →
  Pr (weights e) Y < Pr (weights d) X
bias-increase→probability-decrease d e X Y increased with Pr (weights e) Y Q.<? Pr (weights d) X
... | yes smaller = smaller
... | no absent = ⊥-elim (Q.<-irrefl refl (subst₂ _<_ left right impossible))
  where
  ordered : Pr (weights d) X ≤ Pr (weights e) Y
  ordered = Q.≮⇒≥ absent
  impossible = Q.+-mono-<-≤ increased (Q.+-mono-≤ ordered ordered)
  left = trans (Sign.bias (weights d) X) (normalized d)
  right = trans (Sign.bias (weights e) Y) (normalized e)
