{-# OPTIONS --safe --without-K #-}
module Probability.TupleImageExample where

open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.Nat.Base using (_≤_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Finite using (bool; Finite; product)
open import Probability.FixedWeight using (count)
open import Probability.TupleImages using (valid; valid-at; module Bound; module Enumerated)

q : Fin 2 → Bool → Bool
q zero _ = true
q (suc zero) x = not x
parity : Vec Bool 2 → Bool
parity (a ∷ b ∷ []) = a xor b
module B = Bound bool bool 2 q parity (λ b → b)

covered : ∀ b → b ≡ true → Σ (Vec Bool 2) (λ xs → valid q xs ≡ true × parity xs ≡ b)
covered true refl = (true ∷ false ∷ []) , refl , refl

second-valid : q (suc zero) false ≡ true
second-valid = valid-at q (true ∷ false ∷ []) refl (suc zero)

example : count (λ b → b) (Finite.elements bool) ≤
  product bool (λ i → count (q i) (Finite.elements bool))
example = B.image-bound covered

module I = Enumerated bool bool 2 q parity

odd-in-image : I.image true ≡ true
odd-in-image = I.complete (true ∷ false ∷ []) refl

enumerated-bound = I.cardinality
