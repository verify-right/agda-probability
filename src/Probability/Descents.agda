{-# OPTIONS --safe --without-K #-}
-- Descents of binary words and their exact count.
--
-- A descent of v is a position t < n − 1 with vₜ = 1 and v_{t+1} = 0. A
-- word that starts with 0 and has j descents has its ones in j or j + 1
-- maximal runs; appending a 1 makes exactly j + 1 runs of ones and j + 1
-- runs of zeros. Splitting the ones and zeros into nonempty runs gives
--   #{v ∈ {0,1}^{w+r+1} : v₀ = 0, |v| = w, j descents} = C(w, j)·C(r, j)
-- (`starting-zero`), a classical composition count. The proof computes
-- the counts with the transfer recursion `zero-first`/`one-first` (remove
-- the first letter; `starting-recursion`) and solves the recursion with
-- Pascal's rule.
module Probability.Descents where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; cons; tail; weight; vectors; count; count-++; count-map; count-cong; count-none; choose)

-- Number of descents.
descents : ∀ {n} → Vector n → ℕ
descents {zero} v = 0
descents {suc zero} v = 0
descents {suc (suc n)} v = (if v zero ∧ not (v (suc zero)) then 1 else 0) + descents (tail v)

-- `is b x`: x equals b.
is : Bool → Bool → Bool
is true x = x
is false x = not x

-- Words of length n + 1 that start with b and have weight w and j descents.
starting : Bool → ℕ → ℕ → ℕ → ℕ
starting b n w j = count (λ v → is b (v zero) ∧ ((weight v ≡ᵇ w) ∧ (descents v ≡ᵇ j))) (vectors (suc n))

------------------------------------------------------------------------
-- The transfer recursion.

zero-first one-first : ℕ → ℕ → ℕ → ℕ
zero-first zero w j = if (0 ≡ᵇ w) ∧ (0 ≡ᵇ j) then 1 else 0
zero-first (suc n) w j = zero-first n w j + one-first n w j
one-first zero w j = if (1 ≡ᵇ w) ∧ (0 ≡ᵇ j) then 1 else 0
one-first (suc n) zero j = 0
one-first (suc n) (suc w) zero = one-first n w zero
one-first (suc n) (suc w) (suc j) = one-first n w (suc j) + zero-first n w j

private
  count-cons : ∀ {n} (p : Vector (suc n) → Bool) →
    count p (vectors (suc n)) ≡ count (λ v → p (cons false v)) (vectors n) + count (λ v → p (cons true v)) (vectors n)
  count-cons {n} p = trans (count-++ p (map (cons false) (vectors n)) (map (cons true) (vectors n)))
    (cong₂ _+_ (count-map p (cons false) (vectors n)) (count-map p (cons true) (vectors n)))

  -- Split a count on a Boolean test.
  count-split : ∀ {A : Set} (q p : A → Bool) xs → count p xs ≡ count (λ v → q v ∧ p v) xs + count (λ v → not (q v) ∧ p v) xs
  count-split q p [] = refl
  count-split q p (x ∷ xs) with q x | p x
  ... | true | true = cong suc (count-split q p xs)
  ... | true | false = count-split q p xs
  ... | false | true = trans (cong suc (count-split q p xs)) (sym (NP.+-suc _ _))
  ... | false | false = count-split q p xs

  plus-zero : ∀ a → a + 0 ≡ a
  plus-zero = NP.+-identityʳ

private
  W : ℕ → ∀ {n} → Vector n → Bool
  W w u = weight u ≡ᵇ w

  -- With u₀ = 0, a new first letter 1 adds a descent.
  new-descent : ∀ {n} w (u : Vector (suc n)) j →
    (not (u zero) ∧ (W w u ∧ (((if not (u zero) then 1 else 0) + descents u) ≡ᵇ suc j)))
      ≡ (not (u zero) ∧ (W w u ∧ (descents u ≡ᵇ j)))
  new-descent w u j with u zero
  ... | true = refl
  ... | false = refl

  no-descent : ∀ {n} w (u : Vector (suc n)) →
    (not (u zero) ∧ (W w u ∧ (((if not (u zero) then 1 else 0) + descents u) ≡ᵇ 0))) ≡ false
  no-descent w u = helper (u zero) (W w u) (descents u)
    where
    helper : ∀ x y d → (not x ∧ (y ∧ (((if not x then 1 else 0) + d) ≡ᵇ 0))) ≡ false
    helper true y d = refl
    helper false y d = Data.Bool.Properties.∧-zeroʳ y
      where import Data.Bool.Properties

  -- With u₀ = 1, a new first letter 1 adds no descent.
  old-descents : ∀ {n} w (u : Vector (suc n)) j →
    (u zero ∧ (W w u ∧ (((if not (u zero) then 1 else 0) + descents u) ≡ᵇ j)))
      ≡ (u zero ∧ (W w u ∧ (descents u ≡ᵇ j)))
  old-descents w u j with u zero
  ... | true = refl
  ... | false = refl

starting-recursion : ∀ b n w j → starting b n w j ≡ (if b then one-first n w j else zero-first n w j)
starting-recursion false zero w j = plus-zero _
starting-recursion true zero w j = plus-zero _
starting-recursion false (suc n) w j =
  trans (count-cons {suc n} _)
  (trans (cong₂ _+_ (count-split (λ u → u zero) (λ u → (weight u ≡ᵇ w) ∧ (descents u ≡ᵇ j)) (vectors (suc n)))
                    (count-none _ (λ _ → refl) (vectors (suc n))))
  (trans (plus-zero _)
  (trans (NP.+-comm (starting true n w j) (starting false n w j))
         (cong₂ _+_ (starting-recursion false n w j) (starting-recursion true n w j)))))
starting-recursion true (suc n) zero j =
  trans (count-cons {suc n} _) (cong₂ _+_ (count-none _ (λ _ → refl) (vectors (suc n))) (count-none _ (λ _ → refl) (vectors (suc n))))
starting-recursion true (suc n) (suc w) zero =
  trans (count-cons {suc n} _)
  (trans (cong₂ _+_ (count-none _ (λ _ → refl) (vectors (suc n)))
           (trans (count-split (λ u → u zero) _ (vectors (suc n)))
                  (cong₂ _+_ (count-cong (λ u → old-descents w u 0) (vectors (suc n)))
                             (trans (count-cong (λ u → no-descent w u) (vectors (suc n))) (count-none _ (λ _ → refl) (vectors (suc n)))))))
  (trans (plus-zero _) (starting-recursion true n w 0)))
starting-recursion true (suc n) (suc w) (suc j) =
  trans (count-cons {suc n} _)
  (trans (cong₂ _+_ (count-none _ (λ _ → refl) (vectors (suc n)))
           (trans (count-split (λ u → u zero) _ (vectors (suc n)))
                  (cong₂ _+_ (count-cong (λ u → old-descents w u (suc j)) (vectors (suc n)))
                             (count-cong (λ u → new-descent w u j) (vectors (suc n))))))
  (cong₂ _+_ (starting-recursion true n w (suc j)) (starting-recursion false n w j)))

------------------------------------------------------------------------
-- Solving the recursion.

-- Words starting with 1, with w + 1 ones, r zeros and j descents.
closed-one : ℕ → ℕ → ℕ → ℕ
closed-one w zero zero = 1
closed-one w (suc r) zero = 0
closed-one w zero (suc j) = 0
closed-one w (suc r) (suc j) = choose (suc w) (suc j) * choose r j

private
  one-zero : ∀ n j → one-first n 0 j ≡ 0
  one-zero zero j = refl
  one-zero (suc n) j = refl

  zero-empty : ∀ n w j → n < w → zero-first n w j ≡ 0
  one-empty : ∀ n w j → suc n < w → one-first n w j ≡ 0
  zero-empty zero (suc w) j _ = refl
  zero-empty (suc n) w j (s≤s n<w) = cong₂ _+_ (zero-empty n w j (NP.<-trans (NP.n<1+n n) (s≤s n<w))) (one-empty n w j (s≤s n<w))
  one-empty zero (suc zero) j (s≤s ())
  one-empty zero (suc (suc w)) j _ = refl
  one-empty (suc n) (suc w) zero (s≤s n<w) = one-empty n w zero n<w
  one-empty (suc n) (suc w) (suc j) (s≤s n<w) = cong₂ _+_ (one-empty n w (suc j) n<w) (zero-empty n w j (NP.<-trans (NP.n<1+n n) n<w))

  peel : ∀ {n} w r → suc n ≡ w + suc r → n ≡ w + r
  peel w r e = NP.suc-injective (trans e (NP.+-suc w r))

  shift : ∀ {n} w r → n ≡ suc w + r → n ≡ w + suc r
  shift w r e = trans e (sym (NP.+-suc w r))

  pascal-left : ∀ a b c → a * b + a * c ≡ a * (c + b)
  pascal-left = solve-∀

  pascal-right : ∀ a b c → a * c + b * c ≡ (b + a) * c
  pascal-right = solve-∀

zero-closed : ∀ n w r j → n ≡ w + r → zero-first n w j ≡ choose w j * choose r j
one-closed : ∀ n w r j → n ≡ w + r → one-first n (suc w) j ≡ closed-one w r j

zero-closed zero zero zero zero refl = refl
zero-closed zero zero zero (suc j) refl = refl
zero-closed (suc n) w zero j e =
  subst (λ w → zero-first (suc n) w j ≡ choose w j * choose 0 j) (sym (trans (sym (NP.+-identityʳ w)) (sym e))) (full j)
  where
  open import Relation.Binary.PropositionalEquality using (subst)
  full : ∀ j → zero-first (suc n) (suc n) j ≡ choose (suc n) j * choose 0 j
  full j = trans (cong₂ _+_ (zero-empty n (suc n) j (NP.n<1+n n)) (one-closed n n 0 j (sym (NP.+-identityʳ n)))) (ends j)
    where
    ends : ∀ j → closed-one n 0 j ≡ choose (suc n) j * choose 0 j
    ends zero = refl
    ends (suc j) = sym (NP.*-zeroʳ (choose (suc n) (suc j)))
zero-closed (suc n) zero (suc r) j e =
  trans (cong₂ _+_ (zero-closed n 0 r j (peel 0 r e)) (one-zero n j)) (ends j)
  where
  ends : ∀ j → choose 0 j * choose r j + 0 ≡ choose 0 j * choose (suc r) j
  ends zero = refl
  ends (suc j) = refl
zero-closed (suc n) (suc w) (suc r) j e =
  trans (cong₂ _+_ (zero-closed n (suc w) r j (peel (suc w) r e)) (one-closed n w (suc r) j (shift w r (peel (suc w) r e)))) (ends j)
  where
  ends : ∀ j → choose (suc w) j * choose r j + closed-one w (suc r) j ≡ choose (suc w) j * choose (suc r) j
  ends zero = refl
  ends (suc j) = pascal-left (choose (suc w) (suc j)) (choose r (suc j)) (choose r j)

one-closed zero zero zero zero refl = refl
one-closed zero zero zero (suc j) refl = refl
one-closed (suc n) zero zero j ()
one-closed (suc n) zero (suc r) zero e = one-zero n 0
one-closed (suc n) (suc w) r zero e =
  trans (one-closed n w r 0 (NP.suc-injective e)) (same r)
  where
  same : ∀ r → closed-one w r 0 ≡ closed-one (suc w) r 0
  same zero = refl
  same (suc r) = refl
one-closed (suc n) zero (suc r) (suc j) e =
  trans (cong₂ _+_ (one-zero n (suc j)) (zero-closed n 0 r j (NP.suc-injective e)))
        (cong (_* choose r j) (sym (NP.+-identityʳ (choose 0 j))))
one-closed (suc n) (suc w) zero (suc j) e =
  cong₂ _+_ (one-closed n w 0 (suc j) (NP.suc-injective e))
            (zero-empty n (suc w) j (subst (_< suc w) (sym (trans (NP.suc-injective e) (NP.+-identityʳ w))) (NP.n<1+n w)))
  where open import Relation.Binary.PropositionalEquality using (subst)
one-closed (suc n) (suc w) (suc r) (suc j) e =
  trans (cong₂ _+_ (one-closed n w (suc r) (suc j) (NP.suc-injective e))
                   (zero-closed n (suc w) r j (trans (NP.suc-injective e) (NP.+-suc w r))))
        (pascal-right (choose (suc w) (suc j)) (choose (suc w) j) (choose r j))

-- #{v ∈ {0,1}^{w+r+1} : v₀ = 0, |v| = w, j descents} = C(w, j)·C(r, j).
starting-zero : ∀ w r j → starting false (w + r) w j ≡ choose w j * choose r j
starting-zero w r j = trans (starting-recursion false (w + r) w j) (zero-closed (w + r) w r j refl)
