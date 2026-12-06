{-# OPTIONS --safe --without-K #-}
-- Tuples without repeated entries: the birthday count.
--
-- Among the q-tuples over {0, …, N−1} (`JointInclusion.tuples`), those
-- with pairwise distinct entries number the falling factorial
--   (N)_q = N (N − 1) ⋯ (N − q + 1)      (`injective-count`).
-- So q uniform, independent values collide with probability exactly
-- 1 − (N)_q / N^q (birthday problem), and the injective assignments of q
-- positions into N values are counted by (N)_q. Proof: an injective
-- (q + 1)-tuple is a new head outside an injective q-tuple s, and a
-- duplicate-free s of length q leaves N − q choices (`outside`).
-- Uniform values idealize the hash function; collision resistance of a
-- concrete hash is an assumption, not a consequence.
module Probability.Injective where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_; map; concatMap; allFin; length)
open import Relation.Nullary.Decidable using (does; dec-true; dec-false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (count; count-++; count-map; count-cong; count-none; count-total; total; total-cong)
open import Probability.Finite using (total-swap)
open import Probability.JointInclusion using (tuples)
open import Probability.Occupancy using (others)

module _ {N : ℕ} where
  mem : Fin N → List (Fin N) → Bool
  mem e [] = false
  mem e (x ∷ s) = does (e ≟ x) ∨ mem e s

  distinct : List (Fin N) → Bool
  distinct [] = true
  distinct (x ∷ s) = not (mem x s) ∧ distinct s

-- (N)_q.
falling : ℕ → ℕ → ℕ
falling N zero = 1
falling N (suc q) = (N ∸ q) * falling N q

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

  count-not : ∀ {A : Set} (p : A → Bool) xs → count p xs + count (λ x → not (p x)) xs ≡ length xs
  count-not p [] = refl
  count-not p (x ∷ xs) with p x
  ... | true = cong suc (count-not p xs)
  ... | false = trans (NP.+-suc (count p xs) _) (cong suc (count-not p xs))

  count-∨ : ∀ {A : Set} (p q : A → Bool) → (∀ x → (p x ∧ q x) ≡ false) → ∀ xs →
    count (λ x → p x ∨ q x) xs ≡ count p xs + count q xs
  count-∨ p q d [] = refl
  count-∨ p q d (x ∷ xs) with p x | q x | d x
  ... | true | false | _ = cong suc (count-∨ p q d xs)
  ... | false | true | _ = trans (cong suc (count-∨ p q d xs)) (sym (NP.+-suc _ _))
  ... | false | false | _ = count-∨ p q d xs
  ... | true | true | ()

  sound : ∀ {N} (e x : Fin N) → does (e ≟ x) ≡ true → e ≡ x
  sound e x h with e ≟ x
  ... | Relation.Nullary.Decidable.yes p = p
    where import Relation.Nullary.Decidable

  length-allFin : ∀ N → length (allFin N) ≡ N
  length-allFin N = Data.List.Properties.length-tabulate {n = N} (λ i → i)
    where import Data.List.Properties

  -- Exactly one value equals x.
  one : ∀ {N} (x : Fin N) → count (λ e → does (e ≟ x)) (allFin N) ≡ 1
  one {N} x = NP.+-cancelʳ-≡ (count (λ e → not (does (e ≟ x))) (allFin N)) _ _
    (trans (count-not _ (allFin N)) (trans (length-allFin N) (sym (others N x))))

-- A duplicate-free s has |s| members among the N values.
members : ∀ {N} (s : List (Fin N)) → distinct s ≡ true → count (λ e → mem e s) (allFin N) ≡ length s
members {N} [] _ = count-none (λ e → mem e []) (λ _ → refl) (allFin N)
members {N} (x ∷ s) d = trans (count-∨ (λ e → does (e ≟ x)) (λ e → mem e s) disjoint (allFin N)) (cong₂ _+_ (one x) (members s (∧-right {not (mem x s)} d)))
  where
  ∧-left : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-left {true} _ = refl
  ∧-right : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-right {true} e = e
  not-true : ∀ {b} → not b ≡ true → b ≡ false
  not-true {false} _ = refl
  fresh : mem x s ≡ false
  fresh = not-true (∧-left {not (mem x s)} d)
  disjoint : ∀ e → (does (e ≟ x) ∧ mem e s) ≡ false
  disjoint e with does (e ≟ x) in eq
  ... | false = refl
  ... | true = trans (cong (λ y → mem y s) (sound e x eq)) fresh

-- … and leaves N − |s| values outside.
outside : ∀ {N} (s : List (Fin N)) → distinct s ≡ true → count (λ e → not (mem e s)) (allFin N) ≡ N ∸ length s
outside {N} s d = trans (sym (NP.m+n∸m≡n (count (λ e → mem e s) (allFin N)) _))
  (cong₂ _∸_ (trans (count-not _ (allFin N)) (length-allFin N)) (members s d))

private
  count-concatMap : ∀ {A B : Set} (p : B → Bool) (f : A → List B) xs →
    count p (concatMap f xs) ≡ total (λ x → count p (f x)) xs
  count-concatMap p f [] = refl
  count-concatMap p f (x ∷ xs) = trans (count-++ p (f x) (concatMap f xs)) (cong (count p (f x) +_) (count-concatMap p f xs))

  -- Sums over q-tuples only see tuples of length q.
  on-tuples : ∀ {A : Set} q (I : List A) {f g : List A → ℕ} → (∀ s → length s ≡ q → f s ≡ g s) → total f (tuples q I) ≡ total g (tuples q I)
  on-tuples zero I h = cong (_+ 0) (h [] refl)
  on-tuples (suc q) I {f} {g} h = trans (Probability.Finite.total-concatMap f _ I)
    (trans (total-cong (λ e → trans (map-total f (e ∷_) (tuples q I))
                         (trans (on-tuples q I (λ s l → h (e ∷ s) (cong suc l))) (sym (map-total g (e ∷_) (tuples q I))))) I)
           (sym (Probability.Finite.total-concatMap g _ I)))
    where
    import Probability.Finite
    map-total : ∀ {A B : Set} (f : B → ℕ) (k : A → B) xs → total f (map k xs) ≡ total (λ x → f (k x)) xs
    map-total f k [] = refl
    map-total f k (x ∷ xs) = cong (f (k x) +_) (map-total f k xs)

  gate : ∀ (b : Bool) c → [ b ] * c ≡ (if b then c else 0)
  gate true c = NP.+-identityʳ c
  gate false c = refl

injective-count : ∀ N q → count distinct (tuples q (allFin N)) ≡ falling N q
injective-count N zero = refl
injective-count N (suc q) =
  trans (count-concatMap distinct (λ e → map (e ∷_) (tuples q (allFin N))) (allFin N))
  (trans (total-cong (λ e → trans (count-map distinct (e ∷_) (tuples q (allFin N))) (count-total _ (tuples q (allFin N)))) (allFin N))
  (trans (total-swap (λ e s → [ not (mem e s) ∧ distinct s ]) (allFin N) (tuples q (allFin N)))
  (trans (on-tuples q (allFin N) per-tuple)
  (trans (scale (N ∸ q) (tuples q (allFin N)))
         (cong ((N ∸ q) *_) (trans (sym (count-total distinct (tuples q (allFin N)))) (injective-count N q)))))))
  where
  per-tuple : ∀ s → length s ≡ q → total (λ e → [ not (mem e s) ∧ distinct s ]) (allFin N) ≡ (N ∸ q) * [ distinct s ]
  per-tuple s l with distinct s in d
  ... | false = trans (total-cong (λ e → cong [_] (Data.Bool.Properties.∧-zeroʳ (not (mem e s)))) (allFin N))
                  (trans (Probability.Finite.total-zero (allFin N)) (sym (NP.*-zeroʳ (N ∸ q))))
    where import Data.Bool.Properties; import Probability.Finite
  ... | true = trans (total-cong (λ e → cong [_] (Data.Bool.Properties.∧-identityʳ (not (mem e s)))) (allFin N))
                 (trans (sym (count-total _ (allFin N))) (trans (outside s d) (trans (cong (N ∸_) l) (sym (NP.*-identityʳ (N ∸ q))))))
    where import Data.Bool.Properties
  scale : ∀ c (ss : List (List (Fin N))) → total (λ s → c * [ distinct s ]) ss ≡ c * total (λ s → [ distinct s ]) ss
  scale c [] = sym (NP.*-zeroʳ c)
  scale c (s ∷ ss) = trans (cong (c * [ distinct s ] +_) (scale c ss)) (sym (NP.*-distribˡ-+ c _ _))

-- N = 4, q = 2: 4·3 = 12 of the 16 pairs are distinct; collision 4/16.
private
  example : count distinct (tuples 2 (allFin 4)) ≡ 12
  example = refl
