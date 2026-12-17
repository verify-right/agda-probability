{-# OPTIONS --safe --without-K #-}
-- Union bound for incidence counts under a constant-fibre hypothesis.
--
-- Let k δ v ∈ ℕ count the incidences between objects δ ∈ Δs and points v ∈ Z (for example k δ v = 1 when v ∈ ker δ).
-- Suppose every δ meets exactly κ points of Z, and every point of Z (and of a sublist Bd) lies on exactly P objects.
-- Double counting gives P · |Z| = |Δs| · κ (`double-count`). If an object is bad only when it meets a point of Bd
-- (b δ ≤ Σ_{v ∈ Bd} k δ v), then
--   (Σ_δ b δ) · |Z| ≤ |Bd| · |Δs| · κ                                                 (`incidence-bound`),
-- i.e. the fraction of bad objects is at most |Bd| κ / |Z|. This is the counting form of the union bound in
-- atg_11 §6 (random kernel bound): Δs = square-zero operators of rank L, Z = nonzero vectors, Bd = nonzero vectors of
-- weight ≤ t, κ = 2^{L+H} − 1, |Z| = 2^M − 1, and P is constant by conjugation invariance.
module Probability.IncidenceBound where

open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (total)
open import Probability.Finite using (total-swap; total-mono)

private
  total-const : ∀ {A : Set} (c : ℕ) (xs : List A) → total (λ _ → c) xs ≡ length xs * c
  total-const c [] = refl
  total-const c (x ∷ xs) = cong (c +_) (total-const c xs)

  total-const-on : ∀ {A : Set} {Q : A → Set} (g : A → ℕ) (c : ℕ) → (∀ x → Q x → g x ≡ c) → ∀ xs → All Q xs →
    total g xs ≡ length xs * c
  total-const-on g c e [] [] = refl
  total-const-on g c e (x ∷ xs) (qx ∷ qs) = cong₂ _+_ (e x qx) (total-const-on g c e xs qs)

module _ {D V : Set} (Δs : List D) (k : D → V → ℕ) (Q : V → Set) (P : ℕ)
  (hP : ∀ v → Q v → total (λ δ → k δ v) Δs ≡ P) where

  -- Σ over a list of points of the per-point incidence count.
  by-points : ∀ (Ws : List V) → All Q Ws → total (λ δ → total (k δ) Ws) Δs ≡ length Ws * P
  by-points Ws aw = trans (total-swap k Δs Ws) (total-const-on _ P hP Ws aw)

  double-count : ∀ (Z : List V) (κ : ℕ) → All Q Z → (∀ δ → total (k δ) Z ≡ κ) →
    length Z * P ≡ length Δs * κ
  double-count Z κ az hκ = trans (sym (by-points Z az))
    (trans (total-cong′ (λ δ → hκ δ) Δs) (total-const κ Δs))
    where
    total-cong′ : ∀ {g h : D → ℕ} → (∀ x → g x ≡ h x) → ∀ xs → total g xs ≡ total h xs
    total-cong′ e [] = refl
    total-cong′ e (x ∷ xs) = cong₂ _+_ (e x) (total-cong′ e xs)

  incidence-bound : ∀ (Z Bd : List V) (κ : ℕ) (b : D → ℕ) → All Q Z → All Q Bd → (∀ δ → total (k δ) Z ≡ κ) →
    (∀ δ → b δ ≤ total (k δ) Bd) → total b Δs * length Z ≤ length Bd * (length Δs * κ)
  incidence-bound Z Bd κ b az abd hκ hb = NP.≤-trans (NP.*-monoˡ-≤ (length Z) step)
    (NP.≤-reflexive (trans (cong (_* length Z) (by-points Bd abd)) (trans (NP.*-assoc (length Bd) P (length Z))
      (trans (cong (length Bd *_) (trans (NP.*-comm P (length Z)) (double-count Z κ az hκ))) refl))))
    where
    step : total b Δs ≤ total (λ δ → total (k δ) Bd) Δs
    step = total-mono hb Δs
