{-# OPTIONS --safe --without-K #-}
-- Rejection sampling with draws in Fin 5 and values in Fin 2: draws 0–3
-- are accepted with value d mod 2 and draw 4 is rejected, so k = 2.
-- The counts below agree with enumeration of all 5³ draw sequences.
module Probability.RejectionSamplingExample where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Nat.Base using (ℕ; _*_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.FixedWeight using (Vector; weight)
open import Probability.RejectionSampling

acc : Fin 5 → Bool
acc zero = true
acc (suc zero) = true
acc (suc (suc zero)) = true
acc (suc (suc (suc zero))) = true
acc (suc (suc (suc (suc zero)))) = false

res : Fin 5 → Fin 2
res zero = zero
res (suc zero) = suc zero
res (suc (suc zero)) = zero
res (suc (suc (suc zero))) = suc zero
res (suc (suc (suc (suc zero)))) = zero

open Sampler acc res

fibred : Fibred 2
fibred P with P zero | P (suc zero)
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl

module C = Counts 5 2 2

-- Supports {0} and {1}; three draws.
first second both : Vector 2
first zero = true
first (suc zero) = false
second zero = false
second (suc zero) = true
both _ = true

-- 62 of the 125 sequences of three draws give {0}, 62 give {1}, 1 runs out.
singletons : produced {k = 2} fibred 3 1 [] (first ∷ []) ≡ 62 × produced {k = 2} fibred 3 1 [] (second ∷ []) ≡ 62
singletons = refl , refl

-- `uniform` predicts the same count without enumeration.
predicted : C.outcomes 3 0 1 [] ≡ 62
predicted = refl

-- The full support needs both values: 72 sequences; 53 run out of draws.
full : produced {k = 2} fibred 3 2 [] (both ∷ []) ≡ C.outcomes 3 0 2 [] × C.outcomes 3 0 2 [] ≡ 72 × C.exhausted 3 0 2 [] ≡ 53
full = refl , refl , refl

-- Geometric exhaustion for one value: 1³ = 1 sequence (draw 4 three times).
retries : C.exhausted 3 0 1 [] ≡ 1
retries = refl

-- Two supports of weight 1 from three draws: each of the four pairs comes
-- from 28 sequences and 13 sequences run out (enumeration agrees).
pairs : C.outcomes 3 0 1 (1 ∷ []) ≡ 28 × C.exhausted 3 0 1 (1 ∷ []) ≡ 13
pairs = refl , refl

open import Probability.RejectionLaw using (module Law)
open Law acc res {k = 2} fibred using (value; average)

successes : ΣV 3 (λ ws → value (λ _ _ → 1) (run 3 empty 1 (1 ∷ []) ws)) ≡ 28 * 4
successes = average 3 1 1 (λ _ _ → 1) ((λ _ _ → refl) , (λ _ _ → refl))
