{-# OPTIONS --safe --without-K #-}
-- Finite samplers: a distribution on `Fin n` together with a labelling of
-- its outcomes.
--
--   * `mapS f σ` relabels the outcomes; it preserves the weights, so
--     expectations over `mapS f σ` are expectations over σ of the
--     composite (`E-mapS`).
--   * `point c` always returns `c`; its expectation is the value at `c`
--     (`E-point`).
-- A sampler of C and a function C → C′ give a sampler of C′, and `mapS`
-- is functorial (`mapS-id`, `mapS-∘`).
module Probability.Sampler where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Probability.Rational using (Distribution; E; weights; uniform)

Sampler : Set → Set
Sampler C = Σ ℕ (λ n → Distribution n × (Fin n → C))

-- Relabel the outcomes of a sampler.
mapS : ∀ {C C′ : Set} → (C → C′) → Sampler C → Sampler C′
mapS f (n , d , pick) = n , d , (λ i → f (pick i))

E-mapS : ∀ {C C′ : Set} (f : C → C′) (σ : Sampler C) (g : C′ → ℚ) →
  E (weights (proj₁ (proj₂ σ))) (λ i → g (proj₂ (proj₂ (mapS f σ)) i)) ≡
  E (weights (proj₁ (proj₂ σ))) (λ i → g (f (proj₂ (proj₂ σ) i)))
E-mapS f σ g = P.refl

mapS-id : ∀ {C : Set} (σ : Sampler C) → mapS (λ c → c) σ ≡ σ
mapS-id σ = P.refl

mapS-∘ : ∀ {C C′ C″ : Set} (f : C → C′) (g : C′ → C″) (σ : Sampler C) →
  mapS g (mapS f σ) ≡ mapS (λ c → g (f c)) σ
mapS-∘ f g σ = P.refl

-- The sampler that always returns c.
point : ∀ {C : Set} → C → Sampler C
point c = 1 , uniform 0 , λ _ → c

E-point : ∀ (f : Fin 1 → ℚ) → E (weights (uniform 0)) f ≡ f zero
E-point f = P.trans (QP.+-identityʳ _) (QP.*-identityˡ (f zero))
