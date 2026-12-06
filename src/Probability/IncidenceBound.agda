{-# OPTIONS --safe --without-K #-}
-- Finite incidence bound used in pairwise-agreement list decoding.
-- See Haböck, https://eprint.iacr.org/2022/1216, Appendix A.
module Probability.IncidenceBound where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
import Data.Fin.Properties as FP
open import Data.Bool.Base using (_∧_)
import Data.Bool.Properties as B
open import Data.Fin.Base as F using (Fin; zero; suc)
open import Data.List.Base as List using (List; []; _∷_; length; map; sum)
import Data.List.Properties as LP
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Probability.FixedWeight using (Vector; weight; count; count-cong; total)
open import Probability.WordMoments using (by-coordinates; by-pairs; sum-constant)
import Probability.CauchySchwarz as CS
open import Probability.Finite using (total-zero)
import Algebra.Properties.Semiring.Sum N.+-*-semiring as Σ

private
  sum-map : ∀ {A : Set} (f : A → ℕ) xs → List.sum (map f xs) ≡ total f xs
  sum-map f [] = refl
  sum-map f (x ∷ xs) = cong (f x +_) (sum-map f xs)

  squares-map : ∀ {A : Set} (f : A → ℕ) xs → CS.squares (map f xs) ≡ total (λ x → f x * f x) xs
  squares-map f [] = refl
  squares-map f (x ∷ xs) = cong (f x * f x +_) (squares-map f xs)

  sum-mono : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≤ g i) → Σ.sum f ≤ Σ.sum g
  sum-mono {zero} h = z≤n
  sum-mono {suc n} h = N.+-mono-≤ (h F.zero) (sum-mono (λ i → h (F.suc i)))

  -- A row with one unrestricted diagonal and all other entries ≤ q.
  row-bound : ∀ {n} (i : Fin (suc n)) (f : Fin (suc n) → ℕ) q →
    (∀ j → j ≢ i → f j ≤ q) → Σ.sum f ≤ f i + n * q
  row-bound {n} F.zero f q off = N.+-mono-≤ N.≤-refl
    (N.≤-trans (sum-mono (λ j → off (F.suc j) (λ ()))) (N.≤-reflexive (sum-constant n q)))
  row-bound {suc n} (F.suc i) f q off = N.≤-trans
    (N.+-mono-≤ (off F.zero (λ ())) (row-bound i (λ j → f (F.suc j)) q
      (λ j ne → off (F.suc j) (λ eq → ne (FP.suc-injective eq)))))
    (N.≤-reflexive (regroup (f (F.suc i)) n q))
    where
    regroup : ∀ a n q → q + (a + n * q) ≡ a + suc n * q
    regroup = solve-∀

-- If each pair of distinct columns meets in at most q rows, then the
-- squared total incidence is at most n times the diagonal incidences plus
-- the ordered off-diagonal contribution.
incidence-bound : ∀ {A : Set} {L} (f : A → Vector L) (xs : List A) q →
  (∀ i j → i ≢ j → count (λ x → f x i ∧ f x j) xs ≤ q) →
  total (λ x → weight (f x)) xs * total (λ x → weight (f x)) xs ≤
  length xs * (total (λ x → weight (f x)) xs + L * (Data.Nat.Base.pred L * q))
incidence-bound {A} {zero} f xs q off = subst
  (λ z → z * z ≤ length xs * (z + 0)) (sym (total-zero xs)) z≤n
incidence-bound {A} {suc L} f xs q off = N.≤-trans cauchy
  (N.*-monoʳ-≤ (length xs) (N.≤-trans (N.≤-reflexive (by-pairs f xs))
    (N.≤-trans (sum-mono (λ i → N.≤-trans (row-bound i (λ j → count (λ x → f x i ∧ f x j) xs) q
      (λ j ne → off i j (λ eq → ne (sym eq)))) (N.≤-reflexive (cong (_+ L * q) (diagonal i)))))
      (N.≤-reflexive (trans (Σ.∑-distrib-+ (λ i → count (λ x → f x i) xs) (λ _ → L * q))
        (cong₂ _+_ (sym (by-coordinates f xs)) (sum-constant (suc L) (L * q))))))))
  where
  import Data.Nat.Base
  cauchy : total (λ x → weight (f x)) xs * total (λ x → weight (f x)) xs ≤
    length xs * total (λ x → weight (f x) * weight (f x)) xs
  cauchy = subst (λ z → total (λ x → weight (f x)) xs * total (λ x → weight (f x)) xs ≤ z)
    (cong₂ _*_ (LP.length-map (λ x → weight (f x)) xs) (squares-map (λ x → weight (f x)) xs))
    (subst (λ z → z * z ≤ length (map (λ x → weight (f x)) xs) * CS.squares (map (λ x → weight (f x)) xs))
      (sum-map (λ x → weight (f x)) xs) (CS.cauchy-schwarz (map (λ x → weight (f x)) xs)))

  diagonal : ∀ i → count (λ x → f x i ∧ f x i) xs ≡ count (λ x → f x i) xs
  diagonal i = count-cong (λ x → B.∧-idem (f x i)) xs

-- For exactly a incidences in every column, cancel the positive list size.
-- This is the division-free pairwise-agreement inequality.
exact-column-bound : ∀ {A : Set} {L} (f : A → Vector (suc L)) (xs : List A) a q →
  (∀ i → count (λ x → f x i) xs ≡ a) →
  (∀ i j → i ≢ j → count (λ x → f x i ∧ f x j) xs ≤ q) →
  suc L * (a * a) ≤ length xs * (a + L * q)
exact-column-bound {A} {L} f xs a q column off = N.*-cancelˡ-≤ (suc L)
  (subst₂ _≤_ (left (suc L) a) (right (length xs) (suc L) a (L * q))
    (subst (λ z → z * z ≤ length xs * (z + suc L * (L * q))) total-eq (incidence-bound f xs q off)))
  where
  total-eq : total (λ x → weight (f x)) xs ≡ suc L * a
  total-eq = trans (by-coordinates f xs)
    (trans (Σ.sum-cong-≗ column) (sum-constant (suc L) a))

  left : ∀ l a → (l * a) * (l * a) ≡ l * (l * (a * a))
  left = solve-∀
  right : ∀ n l a d → n * (l * a + l * d) ≡ l * (n * (a + d))
  right = solve-∀

-- If the agreement threshold is above the pairwise-intersection term,
-- subtraction gives the usual list-size inequality without division.
list-size-bound : ∀ {A : Set} {L} (f : A → Vector (suc L)) (xs : List A) a q →
  q ≤ a → length xs * q ≤ a * a →
  (∀ i → count (λ x → f x i) xs ≡ a) →
  (∀ i j → i ≢ j → count (λ x → f x i ∧ f x j) xs ≤ q) →
  suc L * ((a * a) Data.Nat.Base.∸ (length xs * q)) ≤ length xs * (a Data.Nat.Base.∸ q)
list-size-bound {A} {L} f xs a q q≤a nq≤a² column off =
  N.+-cancelˡ-≤ (suc L * (length xs * q)) _ _
    (subst₂ _≤_ left right (exact-column-bound f xs a q column off))
  where
  import Data.Nat.Base
  left : suc L * (a * a) ≡ suc L * (length xs * q) + suc L * ((a * a) Data.Nat.Base.∸ (length xs * q))
  left = trans (cong (suc L *_) (sym (N.m+[n∸m]≡n nq≤a²)))
    (N.*-distribˡ-+ (suc L) (length xs * q) ((a * a) Data.Nat.Base.∸ (length xs * q)))
  right : length xs * (a + L * q) ≡ suc L * (length xs * q) + length xs * (a Data.Nat.Base.∸ q)
  right = trans (cong (λ z → length xs * (z + L * q)) (sym (N.m+[n∸m]≡n q≤a)))
    (rearrange (length xs) L q (a Data.Nat.Base.∸ q))
    where
    rearrange : ∀ n l q d → n * ((q + d) + l * q) ≡ suc l * (n * q) + n * d
    rearrange = solve-∀

private
  open import Data.Bool.Base using (not)
  open import Data.Fin.Properties using (_≟_)
  open import Data.Vec.Base using (allFin; toList)
  open import Relation.Nullary.Decidable using (does)
  import Data.Empty as Empty

  points : List (Fin 3)
  points = toList (allFin 3)

  -- Column i contains every point except i.
  triangle : Fin 3 → Vector 3
  triangle x i = not (does (x ≟ i))

  column-two : ∀ i → count (λ x → triangle x i) points ≡ 2
  column-two F.zero = refl
  column-two (F.suc F.zero) = refl
  column-two (F.suc (F.suc F.zero)) = refl

  pair-one : ∀ i j → i ≢ j → count (λ x → triangle x i ∧ triangle x j) points ≤ 1
  pair-one F.zero F.zero ne = Empty.⊥-elim (ne refl)
  pair-one F.zero (F.suc F.zero) ne = s≤s z≤n
  pair-one F.zero (F.suc (F.suc F.zero)) ne = s≤s z≤n
  pair-one (F.suc F.zero) F.zero ne = s≤s z≤n
  pair-one (F.suc F.zero) (F.suc F.zero) ne = Empty.⊥-elim (ne refl)
  pair-one (F.suc F.zero) (F.suc (F.suc F.zero)) ne = s≤s z≤n
  pair-one (F.suc (F.suc F.zero)) F.zero ne = s≤s z≤n
  pair-one (F.suc (F.suc F.zero)) (F.suc F.zero) ne = s≤s z≤n
  pair-one (F.suc (F.suc F.zero)) (F.suc (F.suc F.zero)) ne = Empty.⊥-elim (ne refl)

  -- Three two-element subsets of three points meet pairwise in one point;
  -- the list-size inequality is sharp: 3·(4−3) ≤ 3·(2−1).
  triangle-bound : 3 ≤ 3
  triangle-bound = list-size-bound triangle points 2 1 (s≤s z≤n) (s≤s (s≤s (s≤s z≤n))) column-two pair-one
