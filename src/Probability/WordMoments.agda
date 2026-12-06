{-# OPTIONS --safe --without-K #-}
-- Second moments of weights of binary words.
--
-- `xor-weight`: |u ⊕ v| + 2|u ∧ v| = |u| + |v|.
-- `common-xor`: |u ∧ r| + |v ∧ r| = |(u ⊕ v) ∧ r| + 2|u ∧ v ∧ r|, so the
-- parity of |u ∧ r| + |v ∧ r| is the parity of |(u ⊕ v) ∧ r|
-- (`odd-common-xor`).
-- `pair-indicator`: 2[p ∧ q] + [p ⊕ q] = [p] + [q] for bits p, q, the
-- identity behind E[z_i z_j] = (P(z_i) + P(z_j) − P(z_i ⊕ z_j))/2.
-- `weight-square`: |v|² = Σ_i Σ_j [v_i ∧ v_j].
-- `odd-count`: the number of weight-b words with odd overlap with a word
-- of weight m, Σ_{j ≤ b, j odd} C(m, j)·C(n − m, b − j) (`odd-overlap′`).
module Probability.WordMoments where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _≡ᵇ_; _≤_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _xor_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (T)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Probability.FixedWeight
  using (Vector; tail; weight; zeros; common; vectors; count; total; upto; choose; odd; weight-cong; odd-overlap; count-cong; count-total; total-cong)
import Algebra.Properties.Semiring.Sum NP.+-*-semiring as Σ
open Σ using (sum)

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

------------------------------------------------------------------------
-- Bits.

pair-indicator : ∀ p q → 2 * [ p ∧ q ] + [ p xor q ] ≡ [ p ] + [ q ]
pair-indicator false false = refl
pair-indicator false true = refl
pair-indicator true false = refl
pair-indicator true true = refl

not-not : ∀ b → not (not b) ≡ b
not-not false = refl
not-not true = refl

odd-+ : ∀ m k → odd (m + k) ≡ odd m xor odd k
odd-+ zero k = refl
odd-+ (suc m) k = trans (cong not (odd-+ m k)) (flip (odd m) (odd k))
  where
  flip : ∀ a b → not (a xor b) ≡ not a xor b
  flip false b = refl
  flip true b = not-not b

odd-double : ∀ k → odd (2 * k) ≡ false
odd-double zero = refl
odd-double (suc k) = trans (cong odd (shift k)) (trans (not-not (odd (2 * k))) (odd-double k))
  where
  shift : ∀ k → 2 * suc k ≡ suc (suc (2 * k))
  shift = solve-∀

------------------------------------------------------------------------
-- Words.

weight-zeros : ∀ {n} (v : Vector n) → weight v + zeros v ≡ n
weight-zeros {zero} v = refl
weight-zeros {suc n} v with v zero
... | true = cong suc (weight-zeros (tail v))
... | false = trans (NP.+-suc (weight (tail v)) (zeros (tail v))) (cong suc (weight-zeros (tail v)))

zeros-∸ : ∀ {n} (v : Vector n) → zeros v ≡ n ∸ weight v
zeros-∸ {n} v = trans (sym (NP.m+n∸m≡n (weight v) (zeros v))) (cong (_∸ weight v) (weight-zeros v))

xor-weight : ∀ {n} (u v : Vector n) → weight (λ i → u i xor v i) + 2 * common u v ≡ weight u + weight v
xor-weight {zero} u v = refl
xor-weight {suc n} u v =
  trans (step (u zero) (v zero) (weight (λ i → u′ i xor v′ i)) (common u′ v′))
    (trans (cong ((([ u zero xor v zero ] + 2 * [ u zero ∧ v zero ])) +_) (xor-weight u′ v′))
      (swap (u zero) (v zero) (weight u′) (weight v′)))
  where
  u′ v′ : Vector n
  u′ i = u (suc i)
  v′ i = v (suc i)
  step : ∀ p q x c → ([ p xor q ] + x) + 2 * ([ p ∧ q ] + c) ≡ ([ p xor q ] + 2 * [ p ∧ q ]) + (x + 2 * c)
  step p q = solve′ [ p xor q ] [ p ∧ q ]
    where
    solve′ : ∀ a b x c → (a + x) + 2 * (b + c) ≡ (a + 2 * b) + (x + 2 * c)
    solve′ = solve-∀
  swap : ∀ p q x y → ([ p xor q ] + 2 * [ p ∧ q ]) + (x + y) ≡ ([ p ] + x) + ([ q ] + y)
  swap p q x y = trans (cong (_+ (x + y)) (trans (NP.+-comm [ p xor q ] _) (pair-indicator p q)))
    (rearrange [ p ] [ q ] x y)
    where
    rearrange : ∀ a b x y → (a + b) + (x + y) ≡ (a + x) + (b + y)
    rearrange = solve-∀

common-xor : ∀ {n} (u v r : Vector n) → common u r + common v r ≡ common (λ i → u i xor v i) r + 2 * common (λ i → u i ∧ v i) r
common-xor u v r = trans (sym (xor-weight (λ i → u i ∧ r i) (λ i → v i ∧ r i)))
  (cong₂ (λ s t → s + 2 * t) (weight-cong (λ i → distrib (u i) (v i) (r i))) (weight-cong (λ i → meet (u i) (v i) (r i))))
  where
  distrib : ∀ a b c → (a ∧ c) xor (b ∧ c) ≡ (a xor b) ∧ c
  distrib false false c = refl
  distrib false true c = refl
  distrib true false false = refl
  distrib true false true = refl
  distrib true true false = refl
  distrib true true true = refl
  meet : ∀ a b c → (a ∧ c) ∧ (b ∧ c) ≡ (a ∧ b) ∧ c
  meet false b c = refl
  meet true false false = refl
  meet true false true = refl
  meet true true false = refl
  meet true true true = refl

-- parity |u ∧ r| ⊕ parity |v ∧ r| = parity |(u ⊕ v) ∧ r|.
odd-common-xor : ∀ {n} (u v r : Vector n) → odd (common u r) xor odd (common v r) ≡ odd (common (λ i → u i xor v i) r)
odd-common-xor u v r = trans (sym (odd-+ (common u r) (common v r)))
  (trans (cong odd (common-xor u v r))
    (trans (odd-+ (common (λ i → u i xor v i) r) (2 * common (λ i → u i ∧ v i) r))
      (trans (cong (odd (common (λ i → u i xor v i) r) xor_) (odd-double (common (λ i → u i ∧ v i) r))) (xor-false _))))
  where
  xor-false : ∀ a → a xor false ≡ a
  xor-false false = refl
  xor-false true = refl

------------------------------------------------------------------------
-- Weight as a sum over coordinates.

weight-sum : ∀ {n} (v : Vector n) → weight v ≡ sum (λ i → [ v i ])
weight-sum {zero} v = refl
weight-sum {suc n} v = cong ([ v zero ] +_) (weight-sum (λ i → v (suc i)))

-- |v|² = Σ_i Σ_j [v_i ∧ v_j].
weight-square : ∀ {n} (v : Vector n) → weight v * weight v ≡ sum (λ i → sum (λ j → [ v i ∧ v j ]))
weight-square v = trans (cong₂ _*_ (weight-sum v) (weight-sum v))
  (trans (Σ.*-distribʳ-sum (sum (λ j → [ v j ])) (λ i → [ v i ]))
    (Σ.sum-cong-≗ (λ i → trans (Σ.*-distribˡ-sum [ v i ] (λ j → [ v j ])) (Σ.sum-cong-≗ (λ j → product (v i) (v j))))))
  where
  product : ∀ a b → [ a ] * [ b ] ≡ [ a ∧ b ]
  product false b = refl
  product true false = refl
  product true true = refl

------------------------------------------------------------------------
-- Sums over lists and over coordinates commute.

total-sum : ∀ {A : Set} {k} (f : A → Fin k → ℕ) xs → total (λ x → sum (f x)) xs ≡ sum (λ i → total (λ x → f x i) xs)
total-sum {k = k} f [] = sym (Σ.sum-replicate-zero k)
total-sum f (x ∷ xs) = trans (cong (sum (f x) +_) (total-sum f xs)) (sym (Σ.∑-distrib-+ (f x) (λ i → total (λ y → f y i) xs)))

-- Σ_x |f x| = Σ_i #{f_i}, Σ_x |f x|² = Σ_i Σ_j #{f_i ∧ f_j}.
by-coordinates : ∀ {A : Set} {n} (f : A → Vector n) xs → total (λ x → weight (f x)) xs ≡ Σ.sum (λ i → count (λ x → f x i) xs)
by-coordinates f xs = trans (total-cong (λ x → weight-sum (f x)) xs)
  (trans (total-sum (λ x i → if f x i then 1 else 0) xs) (Σ.sum-cong-≗ (λ i → sym (count-total (λ x → f x i) xs))))

by-pairs : ∀ {A : Set} {n} (f : A → Vector n) xs →
  total (λ x → weight (f x) * weight (f x)) xs ≡ Σ.sum (λ i → Σ.sum (λ j → count (λ x → f x i ∧ f x j) xs))
by-pairs {n = n} f xs = trans (total-cong (λ x → weight-square (f x)) xs)
  (trans (total-sum (λ x i → Σ.sum {n} (λ j → if f x i ∧ f x j then 1 else 0)) xs)
    (Σ.sum-cong-≗ (λ i → trans (total-sum (λ x j → if f x i ∧ f x j then 1 else 0) xs)
      (Σ.sum-cong-≗ (λ j → sym (count-total (λ x → f x i ∧ f x j) xs))))))


------------------------------------------------------------------------
-- Odd overlaps.

-- The number of weight-b words r with |u ∧ r| odd, for |u| = m.
odd-count : ℕ → ℕ → ℕ → ℕ
odd-count n m b = upto (λ j → if odd j then choose m j * choose (n ∸ m) (b ∸ j) else 0) b

odd-overlap′ : ∀ {n} (u : Vector n) b → count (λ r → (weight r ≡ᵇ b) ∧ odd (common u r)) (vectors n) ≡ odd-count n (weight u) b
odd-overlap′ {n} u b = trans (odd-overlap u b) (cong (λ z → upto (λ j → if odd j then choose (weight u) j * choose z (b ∸ j) else 0) b) (zeros-∸ u))

-- Words of weight 0 never have odd overlap.
odd-count-zero : ∀ n b → odd-count n 0 b ≡ 0
odd-count-zero n b = upto-zero (term {b}) b
  where
  upto-zero : ∀ {g : ℕ → ℕ} → (∀ j → g j ≡ 0) → ∀ b → upto g b ≡ 0
  upto-zero e zero = e 0
  upto-zero e (suc b) = cong₂ _+_ (upto-zero e b) (e (suc b))
  term : ∀ {b} j → (if odd j then choose 0 j * choose n (b ∸ j) else 0) ≡ 0
  term zero = refl
  term (suc j) with odd (suc j)
  ... | true = refl
  ... | false = refl

------------------------------------------------------------------------
-- Sums of a function of a bounded statistic are determined by the
-- counts of its values:
--   Σ_x [p x]·F(s x) = Σ_{v ≤ N} F(v)·#{x : p x, s x = v}   when s ≤ N.

private
  ≡ᵇ-false : ∀ c v → (c ≡ v → ⊥) → (c ≡ᵇ v) ≡ false
  ≡ᵇ-false c v ne with c ≡ᵇ v in e
  ... | false = refl
  ... | true = ⊥-elim (ne (NP.≡ᵇ⇒≡ c v (subst T (sym e) _)))

  upto-zero : ∀ {g : ℕ → ℕ} → (∀ j → g j ≡ 0) → ∀ b → upto g b ≡ 0
  upto-zero e zero = e 0
  upto-zero e (suc b) = cong₂ _+_ (upto-zero e b) (e (suc b))

  upto-cong : ∀ {g h : ℕ → ℕ} → (∀ j → g j ≡ h j) → ∀ b → upto g b ≡ upto h b
  upto-cong e zero = e 0
  upto-cong e (suc b) = cong₂ _+_ (upto-cong e b) (e (suc b))

  upto-+ : ∀ (g h : ℕ → ℕ) b → upto (λ j → g j + h j) b ≡ upto g b + upto h b
  upto-+ g h zero = refl
  upto-+ g h (suc b) = trans (cong (_+ (g (suc b) + h (suc b))) (upto-+ g h b)) (swap (upto g b) (upto h b) (g (suc b)) (h (suc b)))
    where
    swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap = solve-∀

  -- Σ_{v ≤ N} [v < c]·… = 0 and Σ_{v ≤ N} F(v)·[c = v] = F(c) for c ≤ N.
  below : ∀ (F : ℕ → ℕ) c N → N ℕ.< c → upto (λ v → F v * [ c ≡ᵇ v ]) N ≡ 0
  below F c N N<c = upto-zero′ N NP.≤-refl
    where
    upto-zero′ : ∀ M → M ≤ N → upto (λ v → F v * [ c ≡ᵇ v ]) M ≡ 0
    upto-zero′ zero _ = trans (cong (λ b → F 0 * [ b ]) (≡ᵇ-false c 0 (λ e → NP.<-irrefl (sym e) (NP.≤-<-trans ℕ.z≤n N<c)))) (NP.*-zeroʳ (F 0))
    upto-zero′ (suc M) M≤N = cong₂ _+_ (upto-zero′ M (NP.≤-trans (NP.n≤1+n M) M≤N))
      (trans (cong (λ b → F (suc M) * [ b ]) (≡ᵇ-false c (suc M) (λ e → NP.<-irrefl (sym e) (NP.≤-<-trans M≤N N<c)))) (NP.*-zeroʳ (F (suc M))))

  point : ∀ (F : ℕ → ℕ) c N → c ≤ N → upto (λ v → F v * [ c ≡ᵇ v ]) N ≡ F c
  point F zero zero _ = NP.*-identityʳ (F 0)
  point F c (suc N) c≤sN with c NP.≤? N
  ... | yes c≤N = trans (cong₂ _+_ (point F c N c≤N)
          (trans (cong (λ b → F (suc N) * [ b ]) (≡ᵇ-false c (suc N) (λ e → NP.<-irrefl e (ℕ.s≤s c≤N)))) (NP.*-zeroʳ (F (suc N)))))
          (NP.+-identityʳ (F c))
  ... | no c≰N with NP.≤-antisym c≤sN (NP.≰⇒> c≰N)
  ...   | refl = trans (cong₂ _+_ (below F (suc N) N (NP.n<1+n N)) (cong (λ b → F (suc N) * [ b ]) (≡ᵇ-refl N)))
                   (NP.*-identityʳ (F (suc N)))
    where
    ≡ᵇ-refl : ∀ m → (m ≡ᵇ m) ≡ true
    ≡ᵇ-refl zero = refl
    ≡ᵇ-refl (suc m) = ≡ᵇ-refl m

by-value : ∀ {A : Set} (s : A → ℕ) N → (∀ x → s x ≤ N) → (p : A → Bool) (F : ℕ → ℕ) (xs : List A) →
  total (λ x → if p x then F (s x) else 0) xs ≡ upto (λ v → F v * count (λ x → p x ∧ (s x ≡ᵇ v)) xs) N
by-value s N bound p F [] = sym (upto-zero (λ v → NP.*-zeroʳ (F v)) N)
by-value s N bound p F (x ∷ xs) = trans (cong₂ _+_ (head (p x)) (by-value s N bound p F xs))
  (trans (sym (upto-+ _ _ N)) (upto-cong (λ v → sym (NP.*-distribˡ-+ (F v) [ p x ∧ (s x ≡ᵇ v) ] _)) N))
  where
  head : ∀ b → (if b then F (s x) else 0) ≡ upto (λ v → F v * [ b ∧ (s x ≡ᵇ v) ]) N
  head true = sym (point F (s x) N (bound x))
  head false = sym (upto-zero (λ v → NP.*-zeroʳ (F v)) N)

-- Statistics with the same value counts have the same sums.
same-sums : ∀ {A B : Set} (s : A → ℕ) (t : B → ℕ) N → (∀ x → s x ≤ N) → (∀ y → t y ≤ N) →
  (p : A → Bool) (q : B → Bool) (xs : List A) (ys : List B) →
  (∀ v → count (λ x → p x ∧ (s x ≡ᵇ v)) xs ≡ count (λ y → q y ∧ (t y ≡ᵇ v)) ys) →
  ∀ F → total (λ x → if p x then F (s x) else 0) xs ≡ total (λ y → if q y then F (t y) else 0) ys
same-sums s t N bs bt p q xs ys same F =
  trans (by-value s N bs p F xs) (trans (upto-cong (λ v → cong (F v *_) (same v)) N) (sym (by-value t N bt q F ys)))

-- 2·#{c ∧ p ∧ q} + #{c ∧ (p ⊕ q)} = #{c ∧ p} + #{c ∧ q}.
pair-count : ∀ {A : Set} (c p q : A → Bool) xs →
  2 * count (λ x → c x ∧ (p x ∧ q x)) xs + count (λ x → c x ∧ (p x xor q x)) xs ≡ count (λ x → c x ∧ p x) xs + count (λ x → c x ∧ q x) xs
pair-count c p q [] = refl
pair-count c p q (x ∷ xs) = trans (rearrange [ c x ∧ (p x ∧ q x) ] [ c x ∧ (p x xor q x) ] (count (λ x → c x ∧ (p x ∧ q x)) xs) (count (λ x → c x ∧ (p x xor q x)) xs))
  (trans (cong₂ _+_ (head (c x) (p x) (q x)) (pair-count c p q xs)) (swap [ c x ∧ p x ] [ c x ∧ q x ] _ _))
  where
  rearrange : ∀ a b s t → 2 * (a + s) + (b + t) ≡ (2 * a + b) + (2 * s + t)
  rearrange = solve-∀
  swap : ∀ a b s t → (a + b) + (s + t) ≡ (a + s) + (b + t)
  swap = solve-∀
  head : ∀ c p q → 2 * [ c ∧ (p ∧ q) ] + [ c ∧ (p xor q) ] ≡ [ c ∧ p ] + [ c ∧ q ]
  head false p q = refl
  head true p q = pair-indicator p q

-- Σ_{i < n} c = n·c.
sum-constant : ∀ n c → sum {n} (λ _ → c) ≡ n * c
sum-constant zero c = refl
sum-constant (suc n) c = cong (c +_) (sum-constant n c)
