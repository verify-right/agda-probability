{-# OPTIONS --safe --without-K #-}
-- Parity images of weight-one two-bit words.
module Probability.FiniteImageExample where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Nat.Base using (_≤_)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (Finite; bool; vectors≡; module Map)
open import Probability.FixedWeight using (count)

source = vectors≡ bool 2
parity : Vec Bool 2 → Bool
parity (a ∷ b ∷ []) = a xor b
weight-one : Vec Bool 2 → Bool
weight-one (false ∷ false ∷ []) = false
weight-one (false ∷ true ∷ []) = true
weight-one (true ∷ false ∷ []) = true
weight-one (true ∷ true ∷ []) = false

module M = Map source bool parity

-- The only possible odd parity has a weight-one preimage. Thus its
-- number of possible values is at most the number of such inputs.
parity-image-bound : count (λ b → b) (Finite.elements bool) ≤ count weight-one (Finite.elements source)
parity-image-bound = M.restricted-image-bound weight-one (λ b → b) (λ { refl → refl }) (λ { refl → refl }) covered
  where
  covered : ∀ b → b ≡ true → Data.Product.Base.Σ (Vec Bool 2) (λ v → weight-one v ≡ true Data.Product.Base.× parity v ≡ b)
  covered true refl = (true ∷ false ∷ []) , refl , refl
