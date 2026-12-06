{-# OPTIONS --safe --without-K #-}
-- Reduce lower bounds on finite incidences to exact column sizes.
module Probability.IncidenceSelection where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n)
import Data.Nat.Properties as N
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; length; map)
import Data.List.Properties as LP
open import Data.Product.Base using (Σ; _×_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Probability.FixedWeight using (Vector; weight; tail; count; count-map)
open import Probability.Finite using (fin; elements)
open import Probability.SubsetSelection using (select-contained)
open import Probability.IncidenceBound using (list-size-bound)

points : ∀ n → List (Fin n)
points n = elements (fin n)

private
  points-length : ∀ n → length (points n) ≡ n
  points-length zero = refl
  points-length (suc n) = cong suc (trans (LP.length-map F.suc (points n)) (points-length n))

  count-weight : ∀ {n} (u : Vector n) → count u (points n) ≡ weight u
  count-weight {zero} u = refl
  count-weight {suc n} u = cong ((if u F.zero then 1 else 0) +_)
    (trans (count-map u F.suc (points n)) (count-weight (tail u)))

  count-mono : ∀ {A : Set} (p q : A → Bool) xs →
    (∀ x → p x ≡ true → q x ≡ true) → count p xs ≤ count q xs
  count-mono p q [] h = z≤n
  count-mono p q (x ∷ xs) h with p x in ep | q x in eq
  ... | false | false = count-mono p q xs h
  ... | false | true = N.m≤n⇒m≤1+n (count-mono p q xs h)
  ... | true | true = Data.Nat.Base.s≤s (count-mono p q xs h)
    where import Data.Nat.Base
  ... | true | false = ⊥-elim (false≢true (trans (sym eq) (h x ep)))
    where
    false≢true : false ≡ true → Data.Empty.⊥
    false≢true ()
    import Data.Empty

-- Each column may have more than a incidences; select a within it before
-- applying the exact-column theorem. Duplicate points are not introduced.
at-least-list-size-bound : ∀ {n L} (f : Fin n → Vector (suc L)) a q →
  q ≤ a → n * q ≤ a * a →
  (∀ i → a ≤ count (λ x → f x i) (points n)) →
  (∀ i j → i ≢ j → count (λ x → f x i ∧ f x j) (points n) ≤ q) →
  suc L * ((a * a) ∸ (n * q)) ≤ n * (a ∸ q)
at-least-list-size-bound {n} {L} f a q q≤a nq≤a² enough off =
  subst (λ z → suc L * ((a * a) ∸ (z * q)) ≤ z * (a ∸ q)) (points-length n)
    (list-size-bound selected (points n) a q q≤a
      (subst (λ z → z * q ≤ a * a) (sym (points-length n)) nq≤a²) exact selected-off)
  where
  pick : ∀ i → Σ (Vector n) (λ s → weight s ≡ a × (∀ x → s x ≡ true → f x i ≡ true))
  pick i = select-contained (λ x → f x i) a (subst (a ≤_) (count-weight (λ x → f x i)) (enough i))

  selected : Fin n → Vector (suc L)
  selected x i = proj₁ (pick i) x

  exact : ∀ i → count (λ x → selected x i) (points n) ≡ a
  exact i = trans (count-weight (λ x → selected x i)) (proj₁ (proj₂ (pick i)))

  selected-off : ∀ i j → i ≢ j → count (λ x → selected x i ∧ selected x j) (points n) ≤ q
  selected-off i j ne = N.≤-trans (count-mono _ _ (points n) included) (off i j ne)
    where
    included : ∀ x → selected x i ∧ selected x j ≡ true → f x i ∧ f x j ≡ true
    included x h with selected x i in ei | selected x j in ej
    ... | true | true rewrite proj₂ (proj₂ (pick i)) x ei | proj₂ (proj₂ (pick j)) x ej = refl
    ... | false | _ with () ← h
    ... | true | false with () ← h
