{-# OPTIONS --safe --without-K #-}
-- Coordinatewise events of uniform tuples, and leaf coverage in FORS.
--
-- Among the r-tuples over a list I (`JointInclusion.tuples`), those whose
-- entries all satisfy p number count(p, I)^r (`all-tuples`): the entries
-- of a uniform tuple are independent. For I = {0, …, t−1} and p = "≠ ℓ",
-- the q-tuples that avoid a fixed leaf ℓ number (t − 1)^q (`avoid`).
-- Summing over ℓ (`uncovered`):
--   Σ_{s ∈ [t]^q} #{ℓ < t : ℓ ∉ s} = t·(t − 1)^q.
-- Read as probabilities: after q uniform leaf indices s in a FORS tree of
-- t leaves, an independent uniform leaf is outside s with probability
-- (1 − 1/t)^q, and covered with probability 1 − (1 − 1/t)^q. With k
-- trees and independent indices per tree, coverage in all trees has
-- probability (1 − (1 − 1/t)^q)^k, the FORS term of the SPHINCS+ bound
-- (Bernstein et al., "The SPHINCS+ signature framework", CCS 2019;
-- Hülsing and Kudinov, ePrint 2022/346); `all-covered` proves it over
-- per-tree outcomes. The transposition of q digests in [t]^k into k
-- per-tree sequences is a bijection not formalized here.
-- Uniform digests are an idealization of the hash function.
module Probability.Occupancy where

import Data.Empty
import Data.Fin.Properties

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map; concatMap; allFin; tabulate)
open import Data.Bool.ListAction using (all)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (count; count-++; count-map; count-cong; count-none; total; total-cong)
open import Probability.JointInclusion using (tuples)

private
  count-concatMap : ∀ {A B : Set} (p : B → Bool) (f : A → List B) xs →
    count p (concatMap f xs) ≡ total (λ x → count p (f x)) xs
  count-concatMap p f [] = refl
  count-concatMap p f (x ∷ xs) = trans (count-++ p (f x) (concatMap f xs)) (cong (count p (f x) +_) (count-concatMap p f xs))

  gate : ∀ {A : Set} (b : Bool) (g : A → Bool) xs → count (λ s → b ∧ g s) xs ≡ (if b then count g xs else 0)
  gate true g xs = refl
  gate false g xs = count-none _ (λ _ → refl) xs

  gated-total : ∀ {A : Set} (p : A → Bool) c xs → total (λ e → if p e then c else 0) xs ≡ count p xs * c
  gated-total p c [] = refl
  gated-total p c (x ∷ xs) with p x
  ... | true = cong (c +_) (gated-total p c xs)
  ... | false = gated-total p c xs

-- Independence of the coordinates of a uniform tuple.
all-tuples : ∀ {A : Set} (p : A → Bool) r (I : List A) → count (all p) (tuples r I) ≡ count p I ^ r
all-tuples p zero I = refl
all-tuples p (suc r) I =
  trans (count-concatMap (all p) (λ e → map (e ∷_) (tuples r I)) I)
  (trans (total-cong (λ e → trans (count-map (all p) (e ∷_) (tuples r I))
                         (trans (gate (p e) (all p) (tuples r I)) (cong (λ c → if p e then c else 0) (all-tuples p r I)))) I)
         (gated-total p (count p I ^ r) I))

-- {0, …, t − 1} without ℓ has t − 1 elements, for any injective listing.
private
  open import Relation.Nullary.Decidable using (dec-true; dec-false)
  open import Data.Fin.Properties using (suc-injective)
  open import Data.Fin.Base using () renaming (zero to fzero)

  Injective : ∀ {t u} → (Fin t → Fin u) → Set
  Injective f = ∀ {i j} → f i ≡ f j → i ≡ j

  none-equal : ∀ {t u} (f : Fin t → Fin u) (c : Fin u) → (∀ i → f i ≡ c → Data.Empty.⊥) →
    count (λ y → not (does (y ≟ c))) (tabulate f) ≡ t
  none-equal {zero} f c h = refl
  none-equal {suc t} f c h = trans (cong (λ b → (if not b then 1 else 0) + count (λ y → not (does (y ≟ c))) (tabulate (λ i → f (suc i)))) (dec-false (f fzero ≟ c) (h fzero)))
    (cong suc (none-equal (λ i → f (suc i)) c (λ i → h (suc i))))

  one-equal : ∀ {t u} (f : Fin t → Fin u) → Injective f → ∀ ℓ →
    suc (count (λ y → not (does (y ≟ f ℓ))) (tabulate f)) ≡ t
  one-equal {suc t} f inj fzero = trans (cong (λ b → suc ((if not b then 1 else 0) + count (λ y → not (does (y ≟ f fzero))) (tabulate (λ i → f (suc i))))) (dec-true (f fzero ≟ f fzero) refl))
    (cong suc (none-equal (λ i → f (suc i)) (f fzero) (λ i e → Data.Fin.Properties.0≢1+n (sym (inj e)))))
  one-equal {suc t} f inj (suc ℓ) = trans (cong (λ b → suc ((if not b then 1 else 0) + count (λ y → not (does (y ≟ f (suc ℓ)))) (tabulate (λ i → f (suc i))))) (dec-false (f fzero ≟ f (suc ℓ)) (λ e → Data.Fin.Properties.0≢1+n (inj e))))
    (cong suc (one-equal (λ i → f (suc i)) (λ e → suc-injective (inj e)) ℓ))

others : ∀ t (ℓ : Fin t) → suc (count (λ y → not (does (y ≟ ℓ))) (allFin t)) ≡ t
others t ℓ = one-equal (λ i → i) (λ e → e) ℓ

-- q-tuples avoiding ℓ: (t − 1)^q.
avoid : ∀ t (ℓ : Fin t) q → count (all (λ y → not (does (y ≟ ℓ)))) (tuples q (allFin t)) ≡ (t ∸ 1) ^ q
avoid t ℓ q = trans (all-tuples _ q (allFin t)) (cong (λ c → c ^ q) (cong (_∸ 1) (others t ℓ)))

-- Σ_ℓ #{s ∈ [t]^q : ℓ ∉ s} = t·(t − 1)^q.
uncovered : ∀ t q → total (λ ℓ → count (all (λ y → not (does (y ≟ ℓ)))) (tuples q (allFin t))) (allFin t) ≡ t * (t ∸ 1) ^ q
uncovered t q = trans (total-cong (λ ℓ → avoid t ℓ q) (allFin t)) (trans (constant ((t ∸ 1) ^ q) (allFin t)) (cong (_* (t ∸ 1) ^ q) (Data.List.Properties.length-tabulate {n = t} (λ i → i))))
  where
  import Data.List.Properties
  open import Data.List.Base using (length)
  constant : ∀ {A : Set} c (xs : List A) → total (λ _ → c) xs ≡ length xs * c
  constant c [] = refl
  constant c (x ∷ xs) = cong (c +_) (constant c xs)

-- t = 4 leaves, q = 2 earlier indices: 4·3² = 36 of the 4·4² = 64
-- (leaf, pair) combinations leave the leaf uncovered, i.e. a fresh leaf is
-- covered with probability 1 − (3/4)² = 7/16.
private
  example : total (λ ℓ → count (all (λ y → not (does (y ≟ ℓ)))) (tuples 2 (allFin 4))) (allFin 4) ≡ 36
  example = refl

-- k trees, per-tree outcomes. One tree's outcome is a pair (target leaf ℓ,
-- q earlier indices s); it is covered when ℓ ∈ s. Among the t·t^q pairs,
-- t·t^q − t·(t−1)^q are covered (`covered`), and among k-tuples of
-- per-tree outcomes, all k trees are covered in (t·t^q − t·(t−1)^q)^k
-- (`all-covered`), i.e. probability (1 − (1 − 1/t)^q)^k.
module _ (t q : ℕ) where
  open import Data.Product.Base using (_×_; _,_)
  open import Data.List.Base using (length)

  Outcome = Fin t × List (Fin t)

  outcomes : List Outcome
  outcomes = concatMap (λ ℓ → map (ℓ ,_) (tuples q (allFin t))) (allFin t)

  hit : Outcome → Bool
  hit (ℓ , s) = not (all (λ y → not (does (y ≟ ℓ))) s)

  private
    yes : ∀ {A : Set} → A → Bool
    yes _ = true

    count-not : ∀ {A : Set} (p : A → Bool) xs → count p xs + count (λ x → not (p x)) xs ≡ count yes xs
    count-not p [] = refl
    count-not p (x ∷ xs) with p x
    ... | true = cong suc (count-not p xs)
    ... | false = trans (NP.+-suc (count p xs) _) (cong suc (count-not p xs))

    not-not : ∀ b → not (not b) ≡ b
    not-not true = refl
    not-not false = refl

    all-yes : ∀ {A : Set} (s : List A) → all yes s ≡ true
    all-yes [] = refl
    all-yes (x ∷ s) = all-yes s

    constant : ∀ {A : Set} c (xs : List A) → total (λ _ → c) xs ≡ count yes xs * c
    constant c [] = refl
    constant c (x ∷ xs) = cong (c +_) (constant c xs)

    fin′ : ∀ {n} (f : Fin n → Fin t) → count yes (tabulate f) ≡ n
    fin′ {zero} f = refl
    fin′ {suc n} f = cong suc (fin′ (λ i → f (suc i)))

    fin : count yes (allFin t) ≡ t
    fin = fin′ (λ i → i)

    misses : count (λ o → not (hit o)) outcomes ≡ t * (t ∸ 1) ^ q
    misses = trans (count-concatMap _ _ (allFin t))
      (trans (total-cong (λ ℓ → trans (count-map _ (ℓ ,_) (tuples q (allFin t)))
                                  (count-cong (λ s → not-not _) (tuples q (allFin t)))) (allFin t))
             (uncovered t q))

    size : count yes outcomes ≡ t * t ^ q
    size = trans (count-concatMap _ _ (allFin t))
      (trans (total-cong (λ ℓ → trans (count-map yes (ℓ ,_) (tuples q (allFin t)))
                                  (trans (sym (count-cong all-yes (tuples q (allFin t)))) (all-tuples yes q (allFin t)))) (allFin t))
      (trans (constant (count yes (allFin t) ^ q) (allFin t)) (cong₂ (λ a b → a * b ^ q) fin fin)))

  covered : count hit outcomes ≡ t * t ^ q ∸ t * (t ∸ 1) ^ q
  covered = trans (sym (NP.m+n∸n≡m (count hit outcomes) (count (λ o → not (hit o)) outcomes)))
    (cong₂ _∸_ (trans (count-not hit outcomes) size) misses)

  all-covered : ∀ k → count (all hit) (tuples k outcomes) ≡ (t * t ^ q ∸ t * (t ∸ 1) ^ q) ^ k
  all-covered k = trans (all-tuples hit k outcomes) (cong (_^ k) covered)

-- t = 2, q = 1, k = 2: per tree 2·2 − 2·1 = 2 of 4 covered; both trees 4 of 16.
private
  example-k : count (all (hit 2 1)) (tuples 2 (outcomes 2 1)) ≡ 4
  example-k = refl
