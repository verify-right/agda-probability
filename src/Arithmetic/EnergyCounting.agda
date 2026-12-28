{-# OPTIONS --safe --without-K #-}
module Arithmetic.EnergyCounting where

-- Rational counting layer for energy-bounded states (no fermions needed).
--
-- Source (statement used as a hint; proofs here are constructive):
--   ABC finite crossing split, `abc-lean/src/Lib/Combinatorics/Fermion.lean`
--   and `FermionSplit.lean`, lemma `exists_rank_levelTerm_le`: the Lean proof
--   maximises log C(e) - beta*e over a finite range; here beta is replaced by
--   a rational q = a/b > 1 and the maximum is found by exact comparison.
--
-- Energy convention.  `C e` is the number of states of energy at most e.
-- Part 1 is independent of the notion of state.  Part 2 counts Boolean
-- states, i.e. subsets of a list of mode weights `ws`; the energy of a
-- subset is the sum of its weights.  This is the convention of
-- `Arithmetic.FermionEnergy`, where the mode at position p has the odd
-- weight 2p+1 (doubled energy), so `ws = 1 ∷ 3 ∷ 5 ∷ …`.  The state of N
-- independent copies is not treated here; its generating function is the
-- N-th power of the one below.
--
-- Part 1.  Let q = a/b with 0 < b, 0 < a.  Put W e = C e * b^e * a^(D-e),
-- which is a^D * C(e)/q^e.  `argmax W D` is the smallest
-- maximiser m ≤ D of W (decidable, by recursion on D).  If e, e' ≤ D and e+e' = 2m+N, then
--     C e * C e' ≤ C m ^ 2 * q^N,   i.e.   C e * C e' * b^N ≤ C m * C m * a^N.
-- Part 2.  For weights ws and t = p/r with p ≤ r (t ≤ 1; the base case needs it),
--     C e * t^e ≤ ∏ (1 + t^w),   i.e.
--     count ws e * p^e * ∏ r^w ≤ r^e * ∏ (r^w + p^w).
-- With t = 1/q this is C e ≤ q^e ∏ (1+q^(-w)).
-- This module does not prove m < M or any alphabet bound.

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver
open import Data.List.Base using (List; []; _∷_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

------------------------------------------------------------------------
-- Part 1: decidable argmax

step : (W : ℕ → ℕ) (D m : ℕ) → Dec (W (suc D) ≤ W m) → ℕ
step W D m (yes _) = m
step W D m (no _)  = suc D

argmax : (ℕ → ℕ) → ℕ → ℕ
argmax W zero    = zero
argmax W (suc D) = step W D (argmax W D) (W (suc D) ≤? W (argmax W D))

split≤ : ∀ {e D} → e ≤ suc D → e ≤ D ⊎ e ≡ suc D
split≤ {zero}  {D}     z≤n = inj₁ z≤n
split≤ {suc e} {zero}  (s≤s z≤n) = inj₂ refl
split≤ {suc e} {suc D} (s≤s p) with split≤ p
... | inj₁ q    = inj₁ (s≤s q)
... | inj₂ refl = inj₂ refl

step-max : (W : ℕ → ℕ) (D m : ℕ) → (∀ e → e ≤ D → W e ≤ W m)
         → (d : Dec (W (suc D) ≤ W m))
         → ∀ e → e ≤ suc D → W e ≤ W (step W D m d)
step-max W D m ih (yes p) e e≤ with split≤ e≤
... | inj₁ e≤D = ih e e≤D
... | inj₂ refl = p
step-max W D m ih (no ¬p) e e≤ with split≤ e≤
... | inj₁ e≤D = ≤-trans (ih e e≤D) (<⇒≤ (≰⇒> ¬p))
... | inj₂ refl = ≤-refl

step-≤ : (W : ℕ → ℕ) (D m : ℕ) → m ≤ D → (d : Dec (W (suc D) ≤ W m))
       → step W D m d ≤ suc D
step-≤ W D m m≤D (yes _) = m≤n⇒m≤1+n m≤D
step-≤ W D m m≤D (no _)  = ≤-refl

argmax-≤ : (W : ℕ → ℕ) (D : ℕ) → argmax W D ≤ D
argmax-≤ W zero    = z≤n
argmax-≤ W (suc D) =
  step-≤ W D (argmax W D) (argmax-≤ W D) (W (suc D) ≤? W (argmax W D))

argmax-max : (W : ℕ → ℕ) (D : ℕ) → ∀ e → e ≤ D → W e ≤ W (argmax W D)
argmax-max W zero    .zero z≤n = ≤-refl
argmax-max W (suc D) e e≤ =
  step-max W D (argmax W D) (argmax-max W D)
    (W (suc D) ≤? W (argmax W D)) e e≤

------------------------------------------------------------------------
-- Cross-multiplied weight of a count: a^D * C(e) / q^e for q = a/b.

weight : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ
weight C a b D e = C e * (b ^ e * a ^ (D ∸ e))

cancelʳ-pos : ∀ x y P → 0 < P → x * P ≤ y * P → x ≤ y
cancelʳ-pos x y (suc P) _ = *-cancelʳ-≤ x y (suc P)

-- All exponent bookkeeping, with the powers abstracted to atoms.
core : (X X' Y Be Be' Bm BN Ad Ad' Ak AN : ℕ)
     → Be * Be' ≡ Bm * Bm * BN
     → Ak * Ak ≡ Ad * Ad' * AN
     → 0 < Bm * Bm * (Ad * Ad')
     → (X * (Be * Ad)) * (X' * (Be' * Ad')) ≤ (Y * (Bm * Ak)) * (Y * (Bm * Ak))
     → X * X' * BN ≤ Y * Y * AN
core X X' Y Be Be' Bm BN Ad Ad' Ak AN h1 h2 pos ineq =
  cancelʳ-pos (X * X' * BN) (Y * Y * AN) (Bm * Bm * (Ad * Ad')) pos
    (subst₂≤ lhs rhs ineq)
  where
  lhs : (X * (Be * Ad)) * (X' * (Be' * Ad'))
        ≡ X * X' * BN * (Bm * Bm * (Ad * Ad'))
  lhs = trans
    (solve 6 (λ x x' be be' ad ad' →
       (x :* (be :* ad)) :* (x' :* (be' :* ad'))
       := x :* x' :* (be :* be') :* (ad :* ad')) refl X X' Be Be' Ad Ad')
    (trans (cong (λ z → X * X' * z * (Ad * Ad')) h1)
      (solve 5 (λ x x' bm bn ad → x :* x' :* (bm :* bm :* bn) :* ad
                  := x :* x' :* bn :* (bm :* bm :* ad)) refl X X' Bm BN (Ad * Ad')))
  rhs : (Y * (Bm * Ak)) * (Y * (Bm * Ak))
        ≡ Y * Y * AN * (Bm * Bm * (Ad * Ad'))
  rhs = trans
    (solve 3 (λ y bm ak → (y :* (bm :* ak)) :* (y :* (bm :* ak))
                := y :* y :* bm :* bm :* (ak :* ak)) refl Y Bm Ak)
    (trans (cong (λ z → Y * Y * Bm * Bm * z) h2)
      (solve 5 (λ y bm ad ad' an → y :* y :* bm :* bm :* (ad :* ad' :* an)
                  := y :* y :* an :* (bm :* bm :* (ad :* ad'))) refl Y Bm Ad Ad' AN))
  subst₂≤ : ∀ {u v u' v'} → u ≡ u' → v ≡ v' → u ≤ v → u' ≤ v'
  subst₂≤ refl refl p = p

^-pos : ∀ a n → 0 < a → 0 < a ^ n
^-pos (suc a) n _ = m^n>0 (suc a) n

-- Main estimate of Part 1.  With q = a/b, 0 < a, 0 < b:
-- m = argmax (weight C a b D) D satisfies, for e, e' ≤ D with e+e' = m+m+N,
--   C e * C e' * b^N ≤ C m * C m * a^N.
counting-bound : (C : ℕ → ℕ) (a b D : ℕ) → 0 < a → 0 < b
  → ∀ {e e' N} → e ≤ D → e' ≤ D
  → e + e' ≡ argmax (weight C a b D) D + argmax (weight C a b D) D + N
  → C e * C e' * b ^ N ≤ C (argmax (weight C a b D) D) * C (argmax (weight C a b D) D) * a ^ N
counting-bound C a b D a>0 b>0 {e} {e'} {N} e≤ e'≤ eq =
  core (C e) (C e') (C m) (b ^ e) (b ^ e') (b ^ m) (b ^ N)
       (a ^ (D ∸ e)) (a ^ (D ∸ e')) (a ^ (D ∸ m)) (a ^ N)
       hb ha pos
       (*-mono-≤ (argmax-max W D e e≤) (argmax-max W D e' e'≤))
  where
  W = weight C a b D
  m = argmax W D
  m≤ = argmax-≤ W D
  d  = D ∸ e
  d' = D ∸ e'
  k  = D ∸ m
  se : e + d ≡ D
  se = m+[n∸m]≡n e≤
  se' : e' + d' ≡ D
  se' = m+[n∸m]≡n e'≤
  sm : m + k ≡ D
  sm = m+[n∸m]≡n m≤
  hb : b ^ e * b ^ e' ≡ b ^ m * b ^ m * b ^ N
  hb = trans (sym (^-distribˡ-+-* b e e'))
         (trans (cong (b ^_) eq)
           (trans (^-distribˡ-+-* b (m + m) N)
             (cong (_* b ^ N) (^-distribˡ-+-* b m m))))
  total : e + e' + (d + d') ≡ m + m + (k + k)
  total = trans (solve 4 (λ e e' d d' → (e :+ e') :+ (d :+ d') := (e :+ d) :+ (e' :+ d')) refl e e' d d')
            (trans (cong₂ _+_ se se')
              (trans (sym (cong₂ _+_ sm sm))
                (solve 4 (λ m k m' k' → (m :+ k) :+ (m' :+ k') := (m :+ m') :+ (k :+ k')) refl m k m k)))
  bal : N + (d + d') ≡ k + k
  bal = +-cancelˡ-≡ (m + m) _ _
    (trans (solve 3 (λ x n dd → x :+ (n :+ dd) := (x :+ n) :+ dd) refl (m + m) N (d + d'))
      (trans (cong (_+ (d + d')) (sym eq)) total))
  ha : a ^ k * a ^ k ≡ a ^ d * a ^ d' * a ^ N
  ha = trans (sym (^-distribˡ-+-* a k k))
         (trans (cong (a ^_) (sym bal))
           (trans (^-distribˡ-+-* a N (d + d'))
             (trans (cong (a ^ N *_) (^-distribˡ-+-* a d d'))
               (solve 3 (λ n x y → n :* (x :* y) := x :* y :* n) refl (a ^ N) (a ^ d) (a ^ d')))))
  pos : 0 < b ^ m * b ^ m * (a ^ d * a ^ d')
  pos = *-mono-< (*-mono-< (^-pos b m b>0) (^-pos b m b>0)) (*-mono-< (^-pos a d a>0) (^-pos a d' a>0))

------------------------------------------------------------------------
-- Part 2: Boolean modes.  `count ws e` is the number of subsets of the
-- weight list `ws` with total weight at most e.

gate : ∀ {w e} → Dec (w ≤ e) → ℕ → ℕ
gate (yes _) c = c
gate (no _)  c = 0

count : List ℕ → ℕ → ℕ
count []       e = 1
count (w ∷ ws) e = count ws e + gate (w ≤? e) (count ws (e ∸ w))

-- ∏ r^w and ∏ (r^w + p^w) over the weights, with t = p/r.
denom numer : ℕ → ℕ → List ℕ → ℕ
denom p r []       = 1
denom p r (w ∷ ws) = r ^ w * denom p r ws
numer p r []       = 1
numer p r (w ∷ ws) = (r ^ w + p ^ w) * numer p r ws

-- Contribution of the occupied mode, with e = w + e0.
gate-yes : (w e0 p r c0 S T : ℕ)
  → c0 * p ^ e0 * S ≤ r ^ e0 * T
  → c0 * p ^ (w + e0) * (r ^ w * S) ≤ p ^ w * (r ^ (w + e0) * T)
gate-yes w e0 p r c0 S T ih =
  ≤-trans (≤-reflexive
      (trans (cong (λ z → c0 * z * (r ^ w * S)) (^-distribˡ-+-* p w e0))
        (solve 5 (λ c pw pe rw s → c :* (pw :* pe) :* (rw :* s)
                    := pw :* rw :* (c :* pe :* s)) refl c0 (p ^ w) (p ^ e0) (r ^ w) S)))
    (≤-trans (*-monoʳ-≤ (p ^ w * r ^ w) ih)
      (≤-reflexive
        (trans (solve 4 (λ pw rw re t → pw :* rw :* (re :* t) := pw :* ((rw :* re) :* t)) refl (p ^ w) (r ^ w) (r ^ e0) T)
          (cong (λ z → p ^ w * (z * T)) (sym (^-distribˡ-+-* r w e0))))))

gate-step : ∀ {w e} (d : Dec (w ≤ e)) (p r c0 S T : ℕ)
  → c0 * p ^ (e ∸ w) * S ≤ r ^ (e ∸ w) * T
  → gate d c0 * p ^ e * (r ^ w * S) ≤ p ^ w * (r ^ e * T)
gate-step (no _) p r c0 S T ih = z≤n
gate-step {w} {e} (yes w≤e) p r c0 S T ih
  rewrite sym (m+[n∸m]≡n w≤e) | m+n∸m≡n w (e ∸ w)
  = gate-yes w (e ∸ w) p r c0 S T ih

-- Generating-function bound, valid for 0 ≤ p ≤ r, t = p/r:
--   count ws e * t^e ≤ ∏ (1 + t^w).
count-bound : (p r : ℕ) → p ≤ r → (ws : List ℕ) (e : ℕ)
  → count ws e * p ^ e * denom p r ws ≤ r ^ e * numer p r ws
count-bound p r p≤r [] e =
  ≤-trans (≤-reflexive (solve 1 (λ x → con 1 :* x :* con 1 := x) refl (p ^ e)))
    (≤-trans (^-monoˡ-≤ e p≤r) (≤-reflexive (sym (*-identityʳ (r ^ e)))))
count-bound p r p≤r (w ∷ ws) e =
  ≤-trans (≤-reflexive (solve 5 (λ c g pe rw s → (c :+ g) :* pe :* (rw :* s)
                         := rw :* (c :* pe :* s) :+ g :* pe :* (rw :* s)) refl
                         c g (p ^ e) (r ^ w) (denom p r ws)))
    (≤-trans (+-mono-≤ (*-monoʳ-≤ (r ^ w) (count-bound p r p≤r ws e))
                       (gate-step (w ≤? e) p r (count ws (e ∸ w)) (denom p r ws) (numer p r ws)
                          (count-bound p r p≤r ws (e ∸ w))))
      (≤-reflexive (solve 4 (λ rw re t pw → rw :* (re :* t) :+ pw :* (re :* t)
                      := re :* ((rw :+ pw) :* t)) refl (r ^ w) (r ^ e) (numer p r ws) (p ^ w))))
  where g = gate (w ≤? e) (count ws (e ∸ w))
        c = count ws e
