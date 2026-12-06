{-# OPTIONS --safe --without-K #-}
-- Finite tail tables for Theorem 2 and Lemma 5 of
-- https://eprint.iacr.org/2026/656. Each entry is a mass with a common
-- denominator. The omitted tail after the last entry has mass zero.
module Probability.ReliabilityTails where

open import Data.Nat.Base using (ℕ; _+_; _∸_; _≤_; _⊓_; z≤n)
import Data.Nat.Properties as N
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

first : ∀ {n} → Vec ℕ n → ℕ
first [] = 0
first (x ∷ _) = x

tails atoms : ∀ {n} → Vec ℕ n → Vec ℕ n
tails [] = []
tails (x ∷ xs) = let ts = tails xs in (x + first ts) ∷ ts
atoms [] = []
atoms (x ∷ xs) = (x ∸ first xs) ∷ atoms xs

Decreasing : ∀ {n} → Vec ℕ n → Set
Decreasing [] = ⊤
Decreasing (x ∷ xs) = first xs ≤ x × Decreasing xs

necessary : ∀ {n} (xs : Vec ℕ n) → Decreasing (tails xs)
necessary [] = tt
necessary (x ∷ xs) = N.m≤n+m _ x , necessary xs

sufficient : ∀ {n} (ts : Vec ℕ n) → Decreasing ts → tails (atoms ts) ≡ ts
sufficient [] _ = refl
sufficient (x ∷ xs) (le , rest) rewrite sufficient xs rest = cong (_∷ xs) (N.m∸n+n≡m le)

recover-atoms : ∀ {n} (xs : Vec ℕ n) → atoms (tails xs) ≡ xs
recover-atoms [] = refl
recover-atoms (x ∷ xs) = cong₂ _∷_ (N.m+n∸n≡m x (first (tails xs))) (recover-atoms xs)

-- A law over (outcome, reliability) is two atom tables with common
-- denominator D. Its total is the sum of their tails at threshold zero.
module Joint {n} (E C : Vec ℕ n) (D : ℕ) where
  Consistent = Decreasing E × Decreasing C × (first E + first C ≡ D)
  Realizes : Vec ℕ n → Vec ℕ n → Set
  Realizes e c = (tails e ≡ E) × (tails c ≡ C) × (first (tails e) + first (tails c) ≡ D)

  construct : Consistent → Realizes (atoms E) (atoms C)
  construct (de , dc , norm) = e , c , trans (cong₂ _+_ (cong first e) (cong first c)) norm
    where
    e = sufficient E de
    c = sufficient C dc

  required : ∀ e c → Realizes e c → Consistent
  required e c (refl , refl , norm) = necessary e , necessary c , norm

-- Cap the positive-threshold tails at the assigned total for that
-- outcome. This preserves a lower bound. It preserves an upper bound
-- when the assigned total is also an upper bound on the true tail.
clip : ∀ {n} → ℕ → Vec ℕ n → Vec ℕ n
clip b = map (b ⊓_)

private
  first-clip : ∀ {n} b (xs : Vec ℕ n) → first (clip b xs) ≡ b ⊓ first xs
  first-clip b [] = sym (N.⊓-zeroʳ b)
  first-clip b (x ∷ xs) = refl

clip-decreasing : ∀ {n} b (xs : Vec ℕ n) → Decreasing xs → Decreasing (clip b xs)
clip-decreasing b [] _ = tt
clip-decreasing b (x ∷ xs) (le , rest) =
  subst (_≤ b ⊓ x) (sym (first-clip b xs)) (N.⊓-monoʳ-≤ b le) , clip-decreasing b xs rest

attach-total : ∀ {n} b (xs : Vec ℕ n) → Decreasing xs → Decreasing (b ∷ clip b xs)
attach-total b xs dec = subst (_≤ b) (sym (first-clip b xs)) (N.m⊓n≤m b _) , clip-decreasing b xs dec

clip-upper : ∀ {actual b raw} → actual ≤ b → actual ≤ raw → actual ≤ b ⊓ raw
clip-upper = N.⊓-glb

clip-lower : ∀ b {raw actual} → raw ≤ actual → b ⊓ raw ≤ actual
clip-lower b {raw} h = N.≤-trans (N.m⊓n≤n b raw) h
