{-# OPTIONS --safe --without-K #-}
-- D = 4, two trials with probabilities (1/4, 1/4): Pr[≥ 1 success] = 7/16;
-- raising the first to 3/4 gives 13/16 (`Probability.BernoulliTail`).
module Probability.BernoulliTailExample where

open import Data.List.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.BernoulliTail 4 using (tail)

low : tail (1 ∷ 1 ∷ []) 1 ≡ 7
low = refl

high : tail (3 ∷ 1 ∷ []) 1 ≡ 13
high = refl
