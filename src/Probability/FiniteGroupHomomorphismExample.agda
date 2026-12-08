{-# OPTIONS --safe --without-K #-}
module Probability.FiniteGroupHomomorphismExample where

open import Data.Bool.Base using (Bool; false; true)
open import Data.Bool.Properties using (xor-∧-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Finite using (bool)
import Probability.FiniteGroupHomomorphism
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  group = CommutativeRing.+-group xor-∧-commutativeRing
  module F = Probability.FiniteGroupHomomorphism group group bool bool
  module Identity = F.Hom (λ x → x) (λ e → e) (λ _ _ → refl)

-- Both output fibres of the identity map on the XOR group have one element.
false-fibre : Identity.F.fibre false ≡ 1
false-fibre = refl

true-fibre : Identity.F.fibre true ≡ 1
true-fibre = refl

same-fibres : Identity.F.fibre true ≡ Identity.F.fibre false
same-fibres = Identity.fibre-image true
