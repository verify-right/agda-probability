{-# OPTIONS --safe --without-K #-}
-- Natural-number totals Σ_{x ∈ xs} g(x) over lists (`FixedWeight.total`):
-- concatenation, map, filter, Cartesian product and constants.
module Probability.ListTotals where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_; map; filterᵇ; cartesianProduct; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (total; total-+; count)

total-++ : ∀ {A : Set} (g : A → ℕ) xs ys → total g (xs ++ ys) ≡ total g xs + total g ys
total-++ g [] ys = refl
total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (NP.+-assoc (g x) _ _))

total-map : ∀ {A B : Set} (g : B → ℕ) (f : A → B) xs → total g (map f xs) ≡ total (λ x → g (f x)) xs
total-map g f [] = refl
total-map g f (x ∷ xs) = cong (g (f x) +_) (total-map g f xs)

-- Σ over xs × ys = Σ_x Σ_y.
total-cartesian : ∀ {A B : Set} (g : A × B → ℕ) xs ys →
  total g (cartesianProduct xs ys) ≡ total (λ x → total (λ y → g (x , y)) ys) xs
total-cartesian g [] ys = refl
total-cartesian g (x ∷ xs) ys = trans (total-++ g (map (x ,_) ys) (cartesianProduct xs ys))
  (cong₂ _+_ (total-map g (x ,_) ys) (total-cartesian g xs ys))

-- Σ over a filtered list = gated Σ over the list.
total-filterᵇ : ∀ {A : Set} (q : A → Bool) (g : A → ℕ) xs → total g (filterᵇ q xs) ≡ total (λ x → if q x then g x else 0) xs
total-filterᵇ q g [] = refl
total-filterᵇ q g (x ∷ xs) with q x
... | true = cong (g x +_) (total-filterᵇ q g xs)
... | false = total-filterᵇ q g xs

-- Σ_x [q x]·c = #{q}·c.
total-gated-constant : ∀ {A : Set} (q : A → Bool) c xs → total (λ x → if q x then c else 0) xs ≡ count q xs * c
total-gated-constant q c [] = refl
total-gated-constant q c (x ∷ xs) with q x
... | true = cong (c +_) (total-gated-constant q c xs)
... | false = total-gated-constant q c xs

-- A gated sum whose gated terms all equal c.
total-gated : ∀ {A : Set} (q : A → Bool) (g : A → ℕ) c → (∀ x → q x ≡ true → g x ≡ c) → ∀ xs →
  total (λ x → if q x then g x else 0) xs ≡ count q xs * c
total-gated q g c h [] = refl
total-gated q g c h (x ∷ xs) = go (q x) refl
  where
  go : ∀ b → q x ≡ b → (if q x then g x else 0) + total (λ x → if q x then g x else 0) xs ≡ ((if q x then 1 else 0) + count q xs) * c
  go true e rewrite e = cong₂ _+_ (h x e) (total-gated q g c h xs)
  go false e rewrite e = total-gated q g c h xs

-- Σ_x c·g(x) = c·Σ_x g(x).
total-scale : ∀ {A : Set} c (g : A → ℕ) xs → total (λ x → c * g x) xs ≡ c * total g xs
total-scale c g [] = sym (NP.*-zeroʳ c)
total-scale c g (x ∷ xs) = trans (cong (c * g x +_) (total-scale c g xs)) (sym (NP.*-distribˡ-+ c (g x) (total g xs)))

-- The Cartesian product contains one pair for each choice of both entries.
length-cartesian : ∀ {A B : Set} (xs : List A) (ys : List B) →
  length (cartesianProduct xs ys) ≡ length xs * length ys
length-cartesian [] ys = refl
length-cartesian (x ∷ xs) ys = trans (ListProperties.length-++ (map (x ,_) ys))
  (cong₂ _+_ (ListProperties.length-map (x ,_) ys) (length-cartesian xs ys))
  where import Data.List.Properties as ListProperties
