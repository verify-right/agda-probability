{-# OPTIONS --safe --without-K #-}
-- Counting from bounds on lists of distinct witnesses.
--
-- The listed elements of a finite setoid are pairwise inequivalent
-- (`elements-distinct`). Hence the elements satisfying a decidable
-- predicate P form a list of distinct witnesses of P whose length is the
-- count of P (`selected`). A bound on the length of every such list, for
-- example a root bound for a nonzero polynomial
-- (`Polynomial.Roots.IntegralDomain.roots-bound`), therefore bounds the
-- count (`count-bound`). `Members.count-non-members`: m pairwise
-- inequivalent elements leave size − m non-members.
module Probability.DistinctCount where

open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; filter)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (all-filter; All¬⇒¬Any)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Data.List.Relation.Unary.Any as Any using (any?)
open import Probability.FixedWeight using (count-cong; count-none)
open import Probability.FixedWeight using (count)
open import Probability.Finite using (Finite)

-- A decided predicate counted on a list.
count-length : ∀ {a} {A : Set} {X : A → Set a} (d : ∀ x → Dec (X x)) xs →
  count (λ x → does (d x)) xs ≡ length (filter d xs)
count-length d [] = refl
count-length d (x ∷ xs) with d x
... | yes _ = cong suc (count-length d xs)
... | no _ = count-length d xs

-- A zero count means no listed element satisfies the predicate.
count-zero : ∀ {a} {A : Set} {X : A → Set a} (d : ∀ x → Dec (X x)) xs →
  count (λ x → does (d x)) xs ≡ 0 → All (λ x → ¬ X x) xs
count-zero d [] _ = []
count-zero d (x ∷ xs) e with d x
... | no ¬p = ¬p ∷ count-zero d xs e

module _ {ℓ} {S : Setoid 0ℓ ℓ} (FS : Finite S) where
  open Setoid S using (Carrier; _≈_) renaming (refl to ≈-refl)
  open Finite FS using (elements; _≟_; once)

  Distinct : List Carrier → Set ℓ
  Distinct = AllPairs (λ a b → ¬ a ≈ b)

  private
    at-most-once : ∀ xs → (∀ x → count (λ y → does (x ≟ y)) xs ≤ 1) → Distinct xs
    at-most-once [] _ = []
    at-most-once (a ∷ xs) h = count-zero (a ≟_) xs rest ∷ at-most-once xs later
      where
      rest : count (λ y → does (a ≟ y)) xs ≡ 0
      rest with a ≟ a | h a
      ... | yes _ | s≤s le = NP.n≤0⇒n≡0 le
      ... | no ¬r | _ = ⊥-elim (¬r ≈-refl)

      later : ∀ x → count (λ y → does (x ≟ y)) xs ≤ 1
      later x = NP.≤-trans (NP.m≤n+m _ (if does (x ≟ a) then 1 else 0)) (h x)

  elements-distinct : Distinct elements
  elements-distinct = at-most-once elements (λ x → NP.≤-reflexive (once x))

  module _ {a} {X : Carrier → Set a} (d : ∀ x → Dec (X x)) where
    -- The listed elements satisfying X.
    selected : List Carrier
    selected = filter d elements

    selected-distinct : Distinct selected
    selected-distinct = AllPairsP.filter⁺ d elements-distinct

    selected-all : All X selected
    selected-all = all-filter d elements

    -- If every list of distinct witnesses of X has length ≤ n, at most n
    -- listed elements satisfy X.
    count-bound : ∀ {n} → (∀ xs → Distinct xs → All X xs → length xs ≤ n) →
      count (λ x → does (d x)) elements ≤ n
    count-bound bound = subst (_≤ _) (sym (count-length d elements))
      (bound selected selected-distinct selected-all)

-- A conjunction is counted at most as often as its second conjunct.
count-∧ : ∀ {A : Set} (p q : A → Bool) xs → count (λ x → p x ∧ q x) xs ≤ count q xs
count-∧ p q [] = z≤n
count-∧ p q (x ∷ xs) with p x | q x
... | true | true = s≤s (count-∧ p q xs)
... | true | false = count-∧ p q xs
... | false | true = NP.m≤n⇒m≤1+n (count-∧ p q xs)
... | false | false = count-∧ p q xs

module Members {ℓ} {S : Setoid 0ℓ ℓ} (FS : Finite S) where
  open Setoid S using (Carrier; _≈_) renaming (sym to ≈-sym; trans to ≈-trans)
  open Finite FS using (elements; _≟_; once; size)

  -- Membership of y in xs, up to equivalence.
  member : List Carrier → Carrier → Bool
  member xs y = does (any? (y ≟_) xs)

  private
    disjoint-count : ∀ x xs → All (λ b → ¬ x ≈ b) xs → ∀ ys →
      count (member (x ∷ xs)) ys ≡ count (λ y → does (y ≟ x)) ys + count (member xs) ys
    disjoint-count x xs fresh [] = refl
    disjoint-count x xs fresh (y ∷ ys) with y ≟ x | any? (y ≟_) xs
    ... | yes y≈x | yes inside = ⊥-elim (All¬⇒¬Any fresh (Any.map (≈-trans (≈-sym y≈x)) inside))
    ... | yes _ | no _ = cong suc (disjoint-count x xs fresh ys)
    ... | no _ | yes _ = trans (cong suc (disjoint-count x xs fresh ys)) (sym (NP.+-suc _ _))
    ... | no _ | no _ = disjoint-count x xs fresh ys

  -- m pairwise inequivalent elements occupy exactly m listed positions.
  count-members : ∀ xs → Distinct FS xs → count (member xs) elements ≡ length xs
  count-members [] _ = count-none _ (λ _ → refl) elements
  count-members (x ∷ xs) (fresh ∷ distinct) = trans (disjoint-count x xs fresh elements)
    (cong₂ _+_ (trans (count-cong (λ y → Finite.does-sym FS y x) elements) (once x)) (count-members xs distinct))

  -- Hence size = m + #(non-members).
  count-non-members : ∀ xs → Distinct FS xs → count (λ y → not (member xs y)) elements + length xs ≡ size
  count-non-members xs distinct = trans (cong (count (λ y → not (member xs y)) elements +_) (sym (count-members xs distinct)))
    (split elements)
    where
    split : ∀ ys → count (λ y → not (member xs y)) ys + count (member xs) ys ≡ length ys
    split [] = refl
    split (y ∷ ys) with member xs y
    ... | true = trans (NP.+-suc _ _) (cong suc (split ys))
    ... | false = cong suc (split ys)
