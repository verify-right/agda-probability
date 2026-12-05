{-# OPTIONS --safe --without-K #-}
-- Joint moments of a uniform fixed-weight vector (the slice).
--
-- For X uniform of weight w in {0,1}ⁿ and a set S of s coordinates,
--   E[Π_{i∈S} Xᵢ] = C(n − s, w − s)/C(n, w) = (w)_s/(n)_s = C(w, s)/C(n, s).
-- `inside` counts the weight-w vectors containing S (hypergeometric with
-- all of S chosen); `absorb` is C(n+1, k+1)(k+1) = (n+1)C(n, k); iterating
-- it gives the falling-factorial form, cross-multiplied (`falling`).
-- Reference: Sambale and Sinulis, arXiv:2010.16289, §2 (multislices).
module Probability.SliceMoments where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (choose)

-- Falling factorial (n)_s.
ff : ℕ → ℕ → ℕ
ff n zero = 1
ff zero (suc s) = 0
ff (suc n) (suc s) = suc n * ff n s

choose-1 : ∀ n → choose n 1 ≡ n
choose-1 zero = refl
choose-1 (suc n) = cong suc (choose-1 n)

absorb : ∀ n k → choose (suc n) (suc k) * suc k ≡ suc n * choose n k
absorb zero zero = refl
absorb zero (suc k) = refl
absorb (suc n) zero = trans (NP.*-identityʳ _) (trans (cong (λ t → suc (suc t)) (choose-1 n)) (sym (NP.*-identityʳ _)))
absorb (suc n) (suc k) =
  trans (step (choose (suc n) (suc k)) (choose (suc n) (suc (suc k))) k)
    (trans (cong₂ (λ a b → a + choose (suc n) (suc k) + b) (absorb n k) (absorb n (suc k)))
      (trans (regroup (suc n) (choose n k) (choose n (suc k)) (choose (suc n) (suc k)))
        refl))
  ⟨ trans ⟩ fin
  where
  open import Function.Base using (_⟨_⟩_)
  step : ∀ a b k → (a + b) * suc (suc k) ≡ a * suc k + a + b * suc (suc k)
  step = solve-∀
  regroup : ∀ m x y c → m * x + c + m * y ≡ m * (x + y) + c
  regroup = solve-∀
  fin : suc n * choose (suc n) (suc k) + choose (suc n) (suc k) ≡ suc (suc n) * choose (suc n) (suc k)
  fin = solve-∀′ (suc n) (choose (suc n) (suc k))
    where
    solve-∀′ : ∀ m c → m * c + c ≡ suc m * c
    solve-∀′ = solve-∀

-- C(n − s, w − s)·(n)_s = C(n, w)·(w)_s for s ≤ w.
falling : ∀ n w s → s ≤ w → choose (n ∸ s) (w ∸ s) * ff n s ≡ choose n w * ff w s
falling n w zero _ = refl
falling zero (suc w) (suc s) _ = NP.*-zeroʳ (choose (zero ∸ suc s) (w ∸ s))
falling (suc n) (suc w) (suc s) (s≤s s≤w) = begin
  choose (n ∸ s) (w ∸ s) * (suc n * ff n s)      ≡⟨ swap (choose (n ∸ s) (w ∸ s)) (suc n) (ff n s) ⟩
  suc n * (choose (n ∸ s) (w ∸ s) * ff n s)      ≡⟨ cong (suc n *_) (falling n w s s≤w) ⟩
  suc n * (choose n w * ff w s)                  ≡⟨ sym (NP.*-assoc (suc n) (choose n w) (ff w s)) ⟩
  suc n * choose n w * ff w s                    ≡⟨ cong (_* ff w s) (sym (absorb n w)) ⟩
  choose (suc n) (suc w) * suc w * ff w s        ≡⟨ NP.*-assoc (choose (suc n) (suc w)) (suc w) (ff w s) ⟩
  choose (suc n) (suc w) * (suc w * ff w s) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  swap : ∀ a b c → a * (b * c) ≡ b * (a * c)
  swap = solve-∀

------------------------------------------------------------------------
-- Counting vectors that contain S.

open import Probability.FixedWeight using (Vector; weight; zeros; vectors; count; Event; hypergeometric)
open import Probability.WordMoments using (weight-zeros)

choose-above : ∀ n k → suc n ≤ k → choose n k ≡ 0
choose-above zero (suc k) _ = refl
choose-above (suc n) (suc k) (s≤s le) = cong₂ _+_ (choose-above n k le) (choose-above n (suc k) (NP.≤-trans le (NP.n≤1+n k)))

choose-self : ∀ n → choose n n ≡ 1
choose-self zero = refl
choose-self (suc n) = cong₂ _+_ (choose-self n) (choose-above n (suc n) NP.≤-refl)

-- #{v : |v| = w, S ⊆ v} = C(n − |S|, w − |S|).
inside : ∀ {n} (S : Vector n) w → weight S ≤ w → count (Event S w (weight S)) (vectors n) ≡ choose (n ∸ weight S) (w ∸ weight S)
inside {n} S w le = begin
  count (Event S w s) (vectors n)                         ≡⟨ cong (λ b → count (Event S b s) (vectors n)) (sym (NP.m+[n∸m]≡n le)) ⟩
  count (Event S (s + (w ∸ s)) s) (vectors n)             ≡⟨ hypergeometric S s (w ∸ s) ⟩
  choose s s * choose (zeros S) (w ∸ s)                   ≡⟨ cong₂ (λ a z → a * choose z (w ∸ s)) (choose-self s) zeros-eq ⟩
  1 * choose (n ∸ s) (w ∸ s)                              ≡⟨ NP.*-identityˡ _ ⟩
  choose (n ∸ s) (w ∸ s) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  s = weight S
  zeros-eq : zeros S ≡ n ∸ s
  zeros-eq = trans (sym (NP.m+n∸m≡n s (zeros S))) (cong (_∸ s) (weight-zeros S))

-- E[Π_{i∈S} Xᵢ]·C(n, w)·(n)_s = C(n, w)·(w)_s, i.e. E = (w)_s/(n)_s:
-- #{v : |v| = w, S ⊆ v}·(n)_s = C(n, w)·(w)_s.
moment : ∀ {n} (S : Vector n) w → weight S ≤ w →
  count (Event S w (weight S)) (vectors n) * ff n (weight S) ≡ choose n w * ff w (weight S)
moment {n} S w le = trans (cong (_* ff n (weight S)) (inside S w le)) (falling n w (weight S) le)

------------------------------------------------------------------------
-- Conditional inclusion on the slice.
--
-- For U ⊆ T with |U| = m ≤ |T| = m + s ≤ w and X uniform of weight w,
--   Pr[T ⊆ X | U ⊆ X] = (w − m)_s/(n − m)_s                (`conditional`),
-- cross-multiplied:
--   #{|v| = w, T ⊆ v}·(n − m)_s = #{|v| = w, U ⊆ v}·(w − m)_s.
-- This is the inclusion ratio used in the intersection transform: an edge
-- meeting a forced seed U in r of its k points has conditional
-- probability (w − m)_(k−r)/(n − m)_(k−r).

conditional : ∀ {n} (U T : Vector n) w s → weight T ≡ weight U + s → weight T ≤ w →
  count (Event T w (weight T)) (vectors n) * ff (n ∸ weight U) s
    ≡ count (Event U w (weight U)) (vectors n) * ff (w ∸ weight U) s
conditional {n} U T w s eq le = begin
  count (Event T w (weight T)) (vectors n) * ff (n ∸ m) s
    ≡⟨ cong (_* ff (n ∸ m) s) (inside T w le) ⟩
  choose (n ∸ weight T) (w ∸ weight T) * ff (n ∸ m) s
    ≡⟨ cong₂ (λ a b → choose a b * ff (n ∸ m) s) (shift n) (shift w) ⟩
  choose ((n ∸ m) ∸ s) ((w ∸ m) ∸ s) * ff (n ∸ m) s
    ≡⟨ falling (n ∸ m) (w ∸ m) s s≤w-m ⟩
  choose (n ∸ m) (w ∸ m) * ff (w ∸ m) s
    ≡⟨ cong (_* ff (w ∸ m) s) (sym (inside U w m≤w)) ⟩
  count (Event U w m) (vectors n) * ff (w ∸ m) s ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  m = weight U
  shift : ∀ x → x ∸ weight T ≡ (x ∸ m) ∸ s
  shift x = trans (cong (x ∸_) eq) (sym (NP.∸-+-assoc x m s))
  m≤w : m ≤ w
  m≤w = NP.≤-trans (NP.≤-trans (NP.m≤m+n m s) (NP.≤-reflexive (sym eq))) le
  s≤w-m : s ≤ w ∸ m
  s≤w-m = NP.≤-trans (NP.≤-reflexive (sym (NP.m+n∸m≡n m s))) (NP.∸-monoˡ-≤ m (NP.≤-trans (NP.≤-reflexive (sym eq)) le))
