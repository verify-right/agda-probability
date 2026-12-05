{-# OPTIONS --safe --without-K #-}
-- Constructive core deletion (Harel, Mousset and Samotij,
-- arXiv:1904.08212v2, Lemma 3.8, finite form).
--
-- Sets are lists over a type with decidable equality; f is any score on
-- them (natural numbers; rational scores and thresholds after clearing
-- denominators). While some u ∈ U has small marginal,
-- f(U) < f(U − u) + η, delete it (`prune`). Then, for R = prune U:
--   * `loss`: f(U) ≤ f(R) + |U|·η (telescoping; with |U| ≤ dL and
--     η = η′/(dL) the loss is at most η′);
--   * `core`: every u ∈ R has f(R − u) + η ≤ f(R) (`Core`), checked by the
--     executable certificate `is-core` (`is-core-sound`, `prune-certified`);
--   * `sub`: R ⊆ U.
-- Termination: each deletion removes a present element (`shorter`).
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
module Probability.CoreDeletion {A : Set} (_≟_ : DecidableEquality A) (f : List A → ℕ) (η : ℕ) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; _<_; _<ᵇ_; _≤ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; T; not)
open import Data.List.Base using ([]; _∷_; length; filter)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Decidable using (yes; no; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

remove : A → List A → List A
remove u = filter (λ x → ¬? (x ≟ u))

-- u has small marginal in U.
small : List A → A → Bool
small U u = f U <ᵇ f (remove u U) + η

-- First candidate with small marginal.
find : List A → List A → Maybe A
find U [] = nothing
find U (u ∷ us) with small U u
... | true = just u
... | false = find U us

prune : ℕ → List A → List A
prune zero U = U
prune (suc k) U with find U U
... | nothing = U
... | just u = prune k (remove u U)

Core : List A → Set
Core R = All (λ u → f (remove u R) + η ≤ f R) R

is-core : List A → Bool
is-core R = Data.List.Base.all (λ u → f (remove u R) + η ≤ᵇ f R) R
  where import Data.List.Base

private
  find-hit : ∀ U us u → find U us ≡ just u → u ∈ us × small U u ≡ true
  find-hit U (v ∷ us) u e with small U v in s
  find-hit U (v ∷ us) u refl | true = here refl , s
  ... | false with find-hit U us u e
  ... | m , h = there m , h

  find-miss : ∀ U us → find U us ≡ nothing → All (λ u → small U u ≡ false) us
  find-miss U [] e = []
  find-miss U (v ∷ us) e with small U v in s
  ... | false = s ∷ find-miss U us e

  not-small : ∀ U u → small U u ≡ false → f (remove u U) + η ≤ f U
  not-small U u e = N.≮⇒≥ (λ lt → subst T e (N.<⇒<ᵇ lt))

  shorter : ∀ u U → u ∈ U → suc (length (remove u U)) ≤ length U
  shorter u (x ∷ U) (here refl) with x ≟ x
  ... | yes _ = s≤s (N.≤-reflexive refl) ⟨ N.≤-trans ⟩ s≤s (length-filter U)
    where
    open import Function.Base using (_⟨_⟩_)
    length-filter : ∀ V → length (remove x V) ≤ length V
    length-filter V = Data.List.Properties.length-filter (λ y → ¬? (y ≟ x)) V
      where import Data.List.Properties
  ... | no ne with () ← ne refl
  shorter u (x ∷ U) (there m) with x ≟ u
  ... | yes _ = N.≤-trans (shorter u U m) (N.n≤1+n _)
  ... | no _ = s≤s (shorter u U m)

  remove-⊆ : ∀ u U → remove u U ⊆ U
  remove-⊆ u (x ∷ U) m with x ≟ u
  ... | yes _ = there (remove-⊆ u U m)
  remove-⊆ u (x ∷ U) (here refl) | no _ = here refl
  remove-⊆ u (x ∷ U) (there m) | no _ = there (remove-⊆ u U m)

sub : ∀ k U → prune k U ⊆ U
sub zero U m = m
sub (suc k) U m with find U U
... | nothing = m
... | just u = remove-⊆ u U (sub k (remove u U) m)

loss : ∀ k U → f U ≤ f (prune k U) + length U * η
loss zero U = N.m≤m+n (f U) _
loss (suc k) U with find U U in e
... | nothing = N.m≤m+n (f U) _
... | just u with find-hit U U u e
... | m , s = N.≤-trans (N.<⇒≤ (N.<ᵇ⇒< _ _ (subst T (sym s) tt)))
  (N.≤-trans (N.+-monoˡ-≤ η (loss k (remove u U)))
    (N.≤-trans (N.≤-reflexive (N.+-assoc (f (prune k (remove u U))) (length (remove u U) * η) η))
      (N.+-monoʳ-≤ (f (prune k (remove u U))) (N.≤-trans (N.≤-reflexive (N.+-comm (length (remove u U) * η) η))
        (N.*-monoˡ-≤ η (shorter u U m))))))

core : ∀ k U → length U ≤ k → Core (prune k U)
core zero [] _ = []
core (suc k) U le with find U U in e
... | nothing = All.map (λ {u} → not-small U u) (find-miss U U e)
... | just u with find-hit U U u e
... | m , _ = core k (remove u U) (N.≤-pred (N.≤-trans (shorter u U m) le))

is-core-sound : ∀ R → is-core R ≡ true → Core R
is-core-sound R = go R
  where
  import Data.List.Base
  go : ∀ us → Data.List.Base.all (λ v → f (remove v R) + η ≤ᵇ f R) us ≡ true →
       All (λ v → f (remove v R) + η ≤ f R) us
  go [] _ = []
  go (v ∷ vs) e with f (remove v R) + η ≤ᵇ f R in b
  ... | true = N.≤ᵇ⇒≤ _ _ (subst T (sym b) tt) ∷ go vs e

prune-certified : ∀ U → Core (prune (length U) U)
prune-certified U = core (length U) U N.≤-refl
