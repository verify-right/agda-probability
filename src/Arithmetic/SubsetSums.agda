{-# OPTIONS --safe --without-K #-}
module Arithmetic.SubsetSums where

-- Subset sums as a list, and `EnergyCounting.count` as a filtered length.
--
--   subW ws       the weights of all subsets of the weight list ws
--   sumset xs ys  all sums x + y
--
--   `count-subW`    count ws B ≡ #{s ∈ subW ws | s ≤ B}
--   `subW-++`       subW (ws ++ vs) ≡ sumset (subW ws) (subW vs)
--   `count-rep`     the weights of m independent copies of ws are `rep m ws`
--
-- A tuple of m subsets of ws is thus counted by `count (rep m ws)`, and the
-- generating-function bound `EnergyCounting.count-bound` applies to tuples.

open import Arithmetic.EnergyCounting using (count; gate; denom; numer)
open import Arithmetic.FilteredLength using (length-filter-++; length-filter-map; length-filter-cong; length-filter-none)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_)
open import Data.Nat.Properties using (_≤?_; +-comm; +-assoc; *-assoc; *-identityˡ; m+n≤o⇒m≤o∸n; m≤o∸n⇒m+n≤o; m+n≤o⇒m≤o)
open import Data.List.Base using (List; []; _∷_; _++_; map; filter; length; cartesianProductWith)
open import Data.List.Properties using (map-++; map-∘; map-cong; ++-assoc; ++-identityʳ)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)

------------------------------------------------------------------------
-- Definitions

subW : List ℕ → List ℕ
subW []       = 0 ∷ []
subW (w ∷ ws) = subW ws ++ map (w +_) (subW ws)

sumset : List ℕ → List ℕ → List ℕ
sumset = cartesianProductWith _+_

rep : ℕ → List ℕ → List ℕ
rep zero    ws = []
rep (suc m) ws = ws ++ rep m ws

------------------------------------------------------------------------
-- Counting subsets by weight

private
  filter-shift : ∀ w e (d : Dec (w ≤ e)) (L : List ℕ)
    → length (filter (λ x → (w + x) ≤? e) L) ≡ gate d (length (filter (λ x → x ≤? (e ∸ w)) L))
  filter-shift w e (yes w≤e) L =
    length-filter-cong (λ x → (w + x) ≤? e) (λ x → x ≤? (e ∸ w))
      (λ x h → m+n≤o⇒m≤o∸n x (subst (_≤ e) (+-comm w x) h))
      (λ x h → subst (_≤ e) (+-comm x w) (m≤o∸n⇒m+n≤o x w≤e h)) L
  filter-shift w e (no w≰e) L =
    length-filter-none (λ x → (w + x) ≤? e) (λ x h → w≰e (m+n≤o⇒m≤o w h)) L

count-subW : ∀ ws e → count ws e ≡ length (filter (λ x → x ≤? e) (subW ws))
count-subW []       e = refl
count-subW (w ∷ ws) e =
  trans (cong₂ _+_ (count-subW ws e) (cong (gate (w ≤? e)) (count-subW ws (e ∸ w))))
    (sym (trans (length-filter-++ (λ x → x ≤? e) (subW ws) (map (w +_) (subW ws)))
           (cong (length (filter (λ x → x ≤? e) (subW ws)) +_)
             (trans (length-filter-map (λ x → x ≤? e) (w +_) (subW ws))
                    (filter-shift w e (w ≤? e) (subW ws))))))

------------------------------------------------------------------------
-- Subset sums of a concatenation

private
  cpw-++ : ∀ xs ys zs → sumset (xs ++ ys) zs ≡ sumset xs zs ++ sumset ys zs
  cpw-++ []       ys zs = refl
  cpw-++ (x ∷ xs) ys zs =
    trans (cong (map (x +_) zs ++_) (cpw-++ xs ys zs))
          (sym (++-assoc (map (x +_) zs) (sumset xs zs) (sumset ys zs)))

  cpw-shift : ∀ w xs zs → sumset (map (w +_) xs) zs ≡ map (w +_) (sumset xs zs)
  cpw-shift w []       zs = refl
  cpw-shift w (x ∷ xs) zs =
    trans (cong₂ _++_ head-eq (cpw-shift w xs zs))
          (sym (map-++ (w +_) (map (x +_) zs) (sumset xs zs)))
    where
    head-eq : map (λ z → (w + x) + z) zs ≡ map (w +_) (map (x +_) zs)
    head-eq = trans (map-cong (λ z → +-assoc w x z) zs) (map-∘ zs)

  zero-sumset : ∀ zs → sumset (0 ∷ []) zs ≡ zs
  zero-sumset []       = refl
  zero-sumset (z ∷ zs) = cong (z ∷_) (trans (++-identityʳ (map (0 +_) zs)) (map-id′ zs))
    where
    map-id′ : ∀ (ys : List ℕ) → map (0 +_) ys ≡ ys
    map-id′ []       = refl
    map-id′ (y ∷ ys) = cong (y ∷_) (map-id′ ys)

subW-++ : ∀ ws vs → subW (ws ++ vs) ≡ sumset (subW ws) (subW vs)
subW-++ []       vs = sym (zero-sumset (subW vs))
subW-++ (w ∷ ws) vs =
  trans (cong (λ s → s ++ map (w +_) s) (subW-++ ws vs))
    (sym (trans (cpw-++ (subW ws) (map (w +_) (subW ws)) (subW vs))
                (cong (sumset (subW ws) (subW vs) ++_) (cpw-shift w (subW ws) (subW vs)))))

-- Sums of m weights, one from each of m copies.
sums : ℕ → List ℕ → List ℕ
sums zero    L = 0 ∷ []
sums (suc m) L = sumset L (sums m L)

subW-rep : ∀ m ws → subW (rep m ws) ≡ sums m (subW ws)
subW-rep zero    ws = refl
subW-rep (suc m) ws = trans (subW-++ ws (rep m ws)) (cong (sumset (subW ws)) (subW-rep m ws))

------------------------------------------------------------------------
-- Products over a concatenation

denom-++ : ∀ p r ws vs → denom p r (ws ++ vs) ≡ denom p r ws * denom p r vs
denom-++ p r []       vs = sym (*-identityˡ _)
denom-++ p r (w ∷ ws) vs =
  trans (cong (r ^ w *_) (denom-++ p r ws vs)) (sym (*-assoc (r ^ w) (denom p r ws) (denom p r vs)))

numer-++ : ∀ p r ws vs → numer p r (ws ++ vs) ≡ numer p r ws * numer p r vs
numer-++ p r []       vs = sym (*-identityˡ _)
numer-++ p r (w ∷ ws) vs =
  trans (cong ((r ^ w + p ^ w) *_) (numer-++ p r ws vs)) (sym (*-assoc (r ^ w + p ^ w) (numer p r ws) (numer p r vs)))

denom-rep : ∀ p r m ws → denom p r (rep m ws) ≡ denom p r ws ^ m
denom-rep p r zero    ws = refl
denom-rep p r (suc m) ws = trans (denom-++ p r ws (rep m ws)) (cong (denom p r ws *_) (denom-rep p r m ws))

numer-rep : ∀ p r m ws → numer p r (rep m ws) ≡ numer p r ws ^ m
numer-rep p r zero    ws = refl
numer-rep p r (suc m) ws = trans (numer-++ p r ws (rep m ws)) (cong (numer p r ws *_) (numer-rep p r m ws))
