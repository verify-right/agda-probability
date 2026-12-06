{-# OPTIONS --safe --without-K #-}
-- Certified polynomial majorants in the binomial-moment basis.
--
-- A certificate is a list of integer coefficients a₀, a₁, … (signs
-- allowed) defining Q(N) = Σ_k a_k·C(N, k) (`value`). If N takes values in
-- {0, …, J} and the finite check (`check`)
--   [t ≤ N] ≤ Q(N)   for N = 0, …, J
-- succeeds, then for every finite law with nonnegative weights w
-- (`tail-bound`):
--   Σ_x w(x)·[t ≤ N(x)] ≤ Σ_k a_k · S_k,   S_k = Σ_x w(x)·C(N(x), k).
-- This is the finite, univariate case of the moment-bound duality of
-- Bertsimas and Popescu (SIAM J. Optim. 15(3), 2005, §2): any feasible
-- dual polynomial gives a valid bound; optimality is not needed. External
-- optimization may produce the coefficients; validity rests only on
-- `check`, evaluated by Agda.
module Probability.Majorant where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤ᵇ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; 0ℤ; 1ℤ; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Nullary.Decidable using (does; yes)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (choose)

-- Q(N) = Σ_k a_k·C(N, k), coefficients from k = d upward.
value-from : ℕ → List ℤ → ℕ → ℤ
value-from d [] N = 0ℤ
value-from d (a ∷ as) N = a ℤ.* + choose N d ℤ.+ value-from (suc d) as N

value : List ℤ → ℕ → ℤ
value = value-from 0

indicator : Bool → ℤ
indicator true = 1ℤ
indicator false = 0ℤ

-- Check [t ≤ N] ≤ Q(N) for N = 0, …, J.
check : List ℤ → ℕ → ℕ → Bool
check as t zero = does (indicator (t ≤ᵇ 0) ZP.≤? value as 0)
check as t (suc J) = does (indicator (t ≤ᵇ suc J) ZP.≤? value as (suc J)) ∧ check as t J

private
  decided : ∀ a b → does (a ZP.≤? b) ≡ true → a ≤ b
  decided a b e with a ZP.≤? b
  ... | yes p = p

  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} e = refl

  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} e = e

check-sound : ∀ as t J → check as t J ≡ true → ∀ N → N ℕ.≤ J → indicator (t ≤ᵇ N) ≤ value as N
check-sound as t zero ok .zero ℕ.z≤n = decided _ _ ok
check-sound as t (suc J) ok N le with NP.m≤n⇒m<n∨m≡n le
... | inj₂ refl = decided _ _ (∧-left ok)
... | inj₁ (ℕ.s≤s lt) = check-sound as t J (∧-right ok) N lt

------------------------------------------------------------------------
-- Averages.

module Law {X : Set} (w N : X → ℕ) where
  Σ : (X → ℤ) → List X → ℤ
  Σ f [] = 0ℤ
  Σ f (x ∷ xs) = f x ℤ.+ Σ f xs

  -- S_k = Σ_x w(x)·C(N(x), k).
  S : ℕ → List X → ℤ
  S k = Σ (λ x → + w x ℤ.* + choose (N x) k)

  moments-from : ℕ → List ℤ → List X → ℤ
  moments-from d [] xs = 0ℤ
  moments-from d (a ∷ as) xs = a ℤ.* S d xs ℤ.+ moments-from (suc d) as xs

  private
    Σ-zero : ∀ xs → Σ (λ _ → 0ℤ) xs ≡ 0ℤ
    Σ-zero [] = refl
    Σ-zero (x ∷ xs) = trans (ZP.+-identityˡ _) (Σ-zero xs)

    Σ-+ : ∀ f g xs → Σ (λ x → f x ℤ.+ g x) xs ≡ Σ f xs ℤ.+ Σ g xs
    Σ-+ f g [] = refl
    Σ-+ f g (x ∷ xs) = trans (cong (λ t → f x ℤ.+ g x ℤ.+ t) (Σ-+ f g xs)) (sw (f x) (g x) (Σ f xs) (Σ g xs))
      where
      sw : ∀ a b c d → a ℤ.+ b ℤ.+ (c ℤ.+ d) ≡ a ℤ.+ c ℤ.+ (b ℤ.+ d)
      sw = solve-∀

    Σ-cong : ∀ {f g} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
    Σ-cong e [] = refl
    Σ-cong e (x ∷ xs) = cong₂ ℤ._+_ (e x) (Σ-cong e xs)

    Σ-scale : ∀ c f xs → Σ (λ x → c ℤ.* f x) xs ≡ c ℤ.* Σ f xs
    Σ-scale c f [] = sym (ZP.*-zeroʳ c)
    Σ-scale c f (x ∷ xs) = trans (cong (λ t → c ℤ.* f x ℤ.+ t) (Σ-scale c f xs)) (sym (ZP.*-distribˡ-+ c (f x) (Σ f xs)))

    Σ-mono : ∀ {f g} → (∀ x → f x ≤ g x) → ∀ xs → Σ f xs ≤ Σ g xs
    Σ-mono h [] = ZP.≤-refl
    Σ-mono h (x ∷ xs) = ZP.+-mono-≤ (h x) (Σ-mono h xs)

  -- E[Q(N)] = Σ_k a_k S_k.
  linear : ∀ d as xs → Σ (λ x → + w x ℤ.* value-from d as (N x)) xs ≡ moments-from d as xs
  linear d [] xs = trans (Σ-cong (λ x → ZP.*-zeroʳ (+ w x)) xs) (Σ-zero xs)
  linear d (a ∷ as) xs =
    trans (Σ-cong (λ x → re (+ w x) a (+ choose (N x) d) (value-from (suc d) as (N x))) xs)
      (trans (Σ-+ _ _ xs) (cong₂ ℤ._+_ (Σ-scale a _ xs) (linear (suc d) as xs)))
    where
    re : ∀ v a c q → v ℤ.* (a ℤ.* c ℤ.+ q) ≡ a ℤ.* (v ℤ.* c) ℤ.+ v ℤ.* q
    re = solve-∀

  -- Pr[N ≥ t] ≤ Σ_k a_k S_k for a checked certificate.
  tail-bound : ∀ as t J → check as t J ≡ true → ∀ xs → (∀ x → N x ℕ.≤ J) →
    Σ (λ x → + w x ℤ.* indicator (t ≤ᵇ N x)) xs ≤ moments-from 0 as xs
  tail-bound as t J ok xs bounded = subst (Σ (λ x → + w x ℤ.* indicator (t ≤ᵇ N x)) xs ≤_) (linear 0 as xs)
    (Σ-mono (λ x → ZP.*-monoˡ-≤-nonNeg (+ w x) (check-sound as t J ok (N x) (bounded x))) xs)

------------------------------------------------------------------------
-- Example: N ≤ 4, t = 2. The certificate Q(N) = C(N, 2) − C(N, 3) + C(N, 4)
-- satisfies [N ≥ 2] ≤ Q(N) on {0, …, 4} (values 0, 0, 1, 2, 3, against
-- C(N, 2)/1 = 0, 0, 1, 3, 6 for factorial Markov with k = 2): it uses
-- three binomial moments and is pointwise no larger than C(N, 2).

private
  certificate : List ℤ
  certificate = 0ℤ ∷ 0ℤ ∷ 1ℤ ∷ ℤ.- 1ℤ ∷ 1ℤ ∷ []

  valid : check certificate 2 4 ≡ true
  valid = refl
