{-# OPTIONS --safe --without-K #-}
-- Natural-number weights: Pr w event = Σᵢ wᵢ·[event i] counts weighted
-- outcomes. All weights are nonnegative, so the order results of
-- Probability.Order hold without side conditions.
module Probability.Counting where

open import Data.Nat.Base using (ℕ; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Level using (0ℓ)
open import Probability.Weights NP.+-*-commutativeSemiring public
open import Probability.Order NP.+-*-commutativeSemiring using (Ordered; module Properties)

ordered : Ordered 0ℓ
ordered = record
  { _≤_ = _≤_
  ; ≤-reflexive = NP.≤-reflexive
  ; ≤-trans = NP.≤-trans
  ; +-mono = NP.+-mono-≤
  ; *-mono-nonneg = λ {w} _ x≤y → NP.*-monoʳ-≤ w x≤y
  ; 0≤1 = z≤n
  }

open Properties ordered public

nonneg : ∀ {n} (w : Weights n) → Nonneg w
nonneg w i = z≤n
