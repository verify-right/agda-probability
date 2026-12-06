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

-- Matching each feature expectation suffices to match their finite sums.
feature-sum : ∀ {m n K} (u : Weights n) (v : Weights m)
  (f : Fin K → Fin n → Carrier) (g : Fin K → Fin m → Carrier) →
  (∀ k → E u (f k) ≈ E v (g k)) →
  E u (λ i → sum (λ k → f k i)) ≈ E v (λ j → sum (λ k → g k j))
feature-sum {K = K} u v f g match =
  trans (E-sum u f) (trans (sum-cong-≋ {K} match) (sym (E-sum v g)))
  where open import Probability.Joint R using (E-sum)

feature-bounds : ∀ {m n K J} {u : Weights n} {v : Weights m} → Nonneg v →
  (h : Fin m → Carrier)
  (lo₁ : Fin K → Fin n → Carrier) (lo₂ : Fin K → Fin m → Carrier)
  (hi₁ : Fin J → Fin n → Carrier) (hi₂ : Fin J → Fin m → Carrier) →
  (∀ j → sum (λ k → lo₂ k j) ≼ h j) →
  (∀ j → h j ≼ sum (λ k → hi₂ k j)) →
  (∀ k → E u (lo₁ k) ≈ E v (lo₂ k)) →
  (∀ k → E u (hi₁ k) ≈ E v (hi₂ k)) →
  E u (λ i → sum (λ k → lo₁ k i)) ≼ E v h ×
  E v h ≼ E u (λ i → sum (λ k → hi₁ k i))
feature-bounds {u = u} {v} nv h lo₁ lo₂ hi₁ hi₂ lower upper same-lo same-hi =
  bounds {u = u} {v = v} nv h (λ i → sum (λ k → lo₁ k i))
    (λ i → sum (λ k → hi₁ k i)) (λ j → sum (λ k → lo₂ k j))
    (λ j → sum (λ k → hi₂ k j)) lower upper
    (feature-sum u v lo₁ lo₂ same-lo) (feature-sum u v hi₁ hi₂ same-hi)

-- A shared pushforward law gives equal expectations for every observation
-- of that marginal, even when the underlying sample spaces differ.
marginal-feature : ∀ {m n d} (u : Weights n) (v : Weights m)
  (p : Fin n → Fin d) (q : Fin m → Fin d) (f : Fin d → Carrier) →
  map p u ≈ʷ map q v → E u (λ i → f (p i)) ≈ E v (λ j → f (q j))
marginal-feature u v p q f same =
  trans (sym (E-map p u f)) (trans (E-cong same (λ _ → refl)) (E-map q v f))

-- Approximate matching keeps the two one-sided errors explicit.
bounds-with-errors : ∀ {m n} {u : Weights n} {v : Weights m} → Nonneg v →
  (g : Fin m → Carrier) (lo₁ hi₁ : Fin n → Carrier) (lo₂ hi₂ : Fin m → Carrier)
  (εlo εhi : Carrier) →
  (∀ j → lo₂ j ≼ g j) → (∀ j → g j ≼ hi₂ j) →
  E u lo₁ ≼ E v lo₂ + εlo → E v hi₂ ≼ E u hi₁ + εhi →
  E u lo₁ ≼ E v g + εlo × E v g ≼ E u hi₁ + εhi
bounds-with-errors nv g lo₁ hi₁ lo₂ hi₂ εlo εhi lower upper match-lo match-hi =
  trans≤ match-lo (Ordered.+-mono ord (E-mono nv lower) (reflexive≤ refl)) ,
  trans≤ (E-mono nv upper) match-hi
