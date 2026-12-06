{-# OPTIONS --safe --without-K #-}
-- Expectation bounds from pointwise sandwiches and matching expectations.
-- The finite ordered-semiring core of Proposition 2.3 in
-- https://arxiv.org/abs/1001.1593.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using (Level)
import Probability.Order
open import Data.Product.Base using (_×_; _,_)
module Probability.Sandwich {c ℓ} (R : CommutativeSemiring c ℓ) {ℓ′} (ord : Probability.Order.Ordered R ℓ′) where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open CommutativeSemiring R
open import Probability.Weights R
open import Probability.Order R using (module Properties; module Ordered)
open Properties ord using (Nonneg; E-mono)
open Ordered ord using () renaming (_≤_ to _≼_; ≤-trans to trans≤; ≤-reflexive to reflexive≤)

bounds : ∀ {m n} {u : Weights n} {v : Weights m} → Nonneg v →
  (g : Fin m → Carrier) (lo₁ hi₁ : Fin n → Carrier) (lo₂ hi₂ : Fin m → Carrier) →
  (∀ j → lo₂ j ≼ g j) → (∀ j → g j ≼ hi₂ j) →
  E u lo₁ ≈ E v lo₂ → E u hi₁ ≈ E v hi₂ →
  E u lo₁ ≼ E v g × E v g ≼ E u hi₁
bounds nv g l h l′ h′ l′≤g g≤h′ same-l same-h =
  trans≤ (reflexive≤ same-l) (E-mono nv l′≤g) ,
  trans≤ (E-mono nv g≤h′) (reflexive≤ (sym same-h))
