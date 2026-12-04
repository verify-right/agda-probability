{-# OPTIONS --safe --without-K #-}
-- The bias b(n; A, B) = 1 − 2·p̃(n; A, B) of the hypergeometric parity,
-- with p̃ = odd-terms n A B / C(n, B) (`Probability.ParityMonotone`).
--
-- * `odd-plus-empty`: odd-terms + C(n − A, B) ≤ C(n, B): an odd overlap
--   is a nonempty one (counting weight-B words against a fixed weight-A
--   word, `FixedWeight.odd-overlap`, `hypergeometric`).
-- * `nonempty-bound`: n·(C(n, B) − C(n − A, B)) ≤ AB·C(n, B), i.e.
--   Pr[X ≥ 1] ≤ E[X] = AB/n for the hypergeometric overlap X, by
--   telescoping Pascal's rule and absorption.
-- * `bias-positive`: 2AB < n ⇒ 2·odd-terms < C(n, B), i.e. p̃ < 1/2.
-- * `bias-increasing`: 1 ≤ A, B and 2AB < n ⇒ b(n; A, B) < b(n + 1; A, B).
-- * `theorem-6`: the product b_U·b_V·b_W of three such biases, with
--   b_W = 1 − 2w_e/n, strictly increases from n to n + 1. By the
--   piling-up lemma (`Probability.Parity.piling-up`) the coordinate
--   probability of e′ = x·r₂ + r₁·y + e is P(n) = (1 − b_U b_V b_W)/2,
--   so P(n + 1) < P(n): corrected Theorem 6 of ePrint 2026/461 with the
--   explicit hypotheses 2·w_x·w_r2 < n, 2·w_y·w_r1 < n, 2·w_e < n.
module Probability.ParityBias where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Base
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Probability.FixedWeight as FW using (Vector; weight; zeros; common; vectors; count; choose; cons; odd; odd-overlap; hypergeometric; fixed-weight-count; upto)
open import Probability.ParityMonotone using (odd-terms; absorption; positive; parity-decreasing)

------------------------------------------------------------------------
-- A word of weight A.

prefix : ℕ → (n : ℕ) → Vector n
prefix A zero = λ ()
prefix zero (suc n) = cons false (prefix zero n)
prefix (suc A) (suc n) = cons true (prefix A n)

weight-prefix : ∀ A n → A ≤ n → weight (prefix A n) ≡ A
weight-prefix zero zero _ = refl
weight-prefix zero (suc n) _ = weight-prefix zero n z≤n
weight-prefix (suc A) (suc n) (s≤s A≤n) = cong suc (weight-prefix A n A≤n)

zeros-prefix : ∀ A n → A ≤ n → zeros (prefix A n) ≡ n ∸ A
zeros-prefix zero zero _ = refl
zeros-prefix zero (suc n) _ = cong suc (zeros-prefix zero n z≤n)
zeros-prefix (suc A) (suc n) (s≤s A≤n) = zeros-prefix A n A≤n

------------------------------------------------------------------------
-- Odd overlaps are nonempty overlaps.

private
  [_] : Bool → ℕ
  [ b ] = if b then 1 else 0

  count-disjoint : ∀ {X : Set} (p q r : X → Bool) → (∀ x → [ p x ] + [ q x ] ≤ [ r x ]) → ∀ xs → count p xs + count q xs ≤ count r xs
  count-disjoint p q r le [] = z≤n
  count-disjoint p q r le (x ∷ xs) = subst (_≤ [ r x ] + count r xs) (sw [ p x ] (count p xs) [ q x ] (count q xs))
    (NP.+-mono-≤ (le x) (count-disjoint p q r le xs))
    where
    sw : ∀ a b c d → a + c + (b + d) ≡ a + b + (c + d)
    sw = solve-∀

odd-plus-empty : ∀ n A B → A ≤ n → odd-terms n A B + choose (n ∸ A) B ≤ choose n B
odd-plus-empty n A B A≤n =
  subst₂ (λ o e → o + e ≤ choose n B) odd-eq empty-eq
    (subst (count p (vectors n) + count q (vectors n) ≤_) (fixed-weight-count n B)
      (count-disjoint p q (λ v → weight v ≡ᵇ B) pt (vectors n)))
  where
  x = prefix A n
  p q : Vector n → Bool
  p v = (weight v ≡ᵇ B) ∧ odd (common x v)
  q v = FW.Event x B 0 v
  pt : ∀ v → [ p v ] + [ q v ] ≤ [ weight v ≡ᵇ B ]
  pt v with weight v ≡ᵇ B | common x v
  ... | false | _ = z≤n
  ... | true | zero = NP.≤-refl
  ... | true | suc c with odd (suc c)
  ...   | true = NP.≤-refl
  ...   | false = z≤n
  odd-eq : count p (vectors n) ≡ odd-terms n A B
  odd-eq = trans (odd-overlap x B) (cong₂ (λ a z → upto (λ j → if odd j then choose a j * choose z (B ∸ j) else 0) B) (weight-prefix A n A≤n) (zeros-prefix A n A≤n))
  empty-eq : count q (vectors n) ≡ choose (n ∸ A) B
  empty-eq = trans (hypergeometric x 0 B) (trans (NP.+-identityʳ _) (cong (λ z → choose z B) (zeros-prefix A n A≤n)))

------------------------------------------------------------------------
-- Pr[X ≥ 1] ≤ AB/n.

private
  choose-step : ∀ n b → choose n b ≤ choose (suc n) b
  choose-step n zero = NP.≤-refl
  choose-step n (suc b) = NP.m≤n+m (choose n (suc b)) (choose n b)

  -- C(a + 1 + m, b + 1) ≤ C(m, b + 1) + (a + 1)·C(a + m, b).
  telescope : ∀ a m b → choose (suc a + m) (suc b) ≤ choose m (suc b) + suc a * choose (a + m) b
  telescope zero m b = NP.≤-reflexive (trans (NP.+-comm (choose m b) _) (cong (choose m (suc b) +_) (sym (NP.+-identityʳ _))))
  telescope (suc a) m b =
    NP.≤-trans (NP.+-monoʳ-≤ x (telescope a m b))
      (subst (x + (y + suc a * z) ≤_) (re x y a)
        (NP.+-monoʳ-≤ x (NP.+-monoʳ-≤ y (NP.*-monoʳ-≤ (suc a) (choose-step (a + m) b)))))
    where
    x = choose (suc a + m) b
    y = choose m (suc b)
    z = choose (a + m) b
    re : ∀ x y a → x + (y + suc a * x) ≡ y + suc (suc a) * x
    re = solve-∀

-- n·C(n, B) ≤ n·C(n − A, B) + AB·C(n, B), with n = A + m.
nonempty-bound : ∀ A m B → (A + m) * choose (A + m) B ≤ (A + m) * choose m B + A * B * choose (A + m) B
nonempty-bound zero m B = NP.m≤m+n _ _
nonempty-bound (suc a) m zero = NP.≤-reflexive (sym (trans (cong ((suc a + m) * 1 +_) (re (suc a))) (NP.+-identityʳ _)))
  where
  re : ∀ a → a * 0 * 1 ≡ 0
  re = solve-∀
nonempty-bound (suc a) m (suc b) =
  subst (_≤ N * choose m (suc b) + suc a * suc b * choose N (suc b)) refl
    (NP.≤-trans (NP.*-monoʳ-≤ N (telescope a m b))
      (NP.≤-reflexive (trans (NP.*-distribˡ-+ N (choose m (suc b)) (suc a * choose (a + m) b))
        (cong (N * choose m (suc b) +_) (trans (re N (suc a) (choose (a + m) b)) (trans (cong (suc a *_) (sym (absorption (a + m) b))) (re′ (suc a) (suc b) (choose N (suc b)))))))))
  where
  N = suc a + m
  re : ∀ N a z → N * (a * z) ≡ a * (N * z)
  re = solve-∀
  re′ : ∀ a b c → a * (b * c) ≡ a * b * c
  re′ = solve-∀

-- p̃ < 1/2 when 2AB < n.
bias-positive : ∀ n A B → 1 ≤ A → A ≤ n → 2 * (A * B) < n → 2 * odd-terms n A B < choose n B
bias-positive n A B 1≤A A≤n 2AB<n with NP.m≤n⇒∃[o]m+o≡n A≤n
... | m , refl = NP.*-cancelˡ-< n _ _ (NP.≤-<-trans step strict)
  where
  n′ = A + m
  O = odd-terms n′ A B
  C = choose n′ B
  E = choose m B
  em : n′ ∸ A ≡ m
  em = NP.m+n∸m≡n A m
  ope : O + E ≤ C
  ope = subst (λ z → O + choose z B ≤ C) em (odd-plus-empty n′ A B A≤n)
  nO≤ : n′ * O ≤ A * B * C
  nO≤ = NP.+-cancelʳ-≤ (n′ * E) (n′ * O) (A * B * C)
    (NP.≤-trans (subst (_≤ n′ * C) (NP.*-distribˡ-+ n′ O E) (NP.*-monoʳ-≤ n′ ope))
      (subst (n′ * C ≤_) (NP.+-comm (n′ * E) _) (nonempty-bound A m B)))
  step : n′ * (2 * O) ≤ 2 * (A * B) * C
  step = subst₂ _≤_ (re₁ n′ O) (re₂ A B C) (NP.*-monoʳ-≤ 2 nO≤)
    where
    re₁ : ∀ n o → 2 * (n * o) ≡ n * (2 * o)
    re₁ = solve-∀
    re₂ : ∀ a b c → 2 * (a * b * c) ≡ 2 * (a * b) * c
    re₂ = solve-∀
  B≤n : B ≤ n′
  B≤n = NP.≤-trans (NP.m≤n*m B (2 * A) {{Data.Nat.Base.>-nonZero (NP.*-monoʳ-< 2 1≤A)}}) (NP.≤-trans (NP.≤-reflexive (re A B)) (NP.<⇒≤ 2AB<n))
    where
    re : ∀ a b → 2 * a * b ≡ 2 * (a * b)
    re = solve-∀
  strict : 2 * (A * B) * C < n′ * C
  strict = NP.*-monoˡ-< C {{Data.Nat.Base.>-nonZero Cpos}} 2AB<n
    where
    Cpos : 0 < C
    Cpos with NP.m≤n⇒∃[o]m+o≡n B≤n
    ... | o , eq = subst (λ t → 0 < choose t B) eq (positive B o)

------------------------------------------------------------------------
-- The bias 1 − 2p̃ = bias-num / C(n, B) increases with n.

bias-num : ℕ → ℕ → ℕ → ℕ
bias-num n A B = choose n B ∸ 2 * odd-terms n A B

private
  A≤n : ∀ n A B → 1 ≤ B → 2 * (A * B) < n → A ≤ n
  A≤n n A B 1≤B lt = NP.≤-trans (NP.m≤m*n A B {{Data.Nat.Base.>-nonZero 1≤B}}) (NP.≤-trans (NP.m≤n*m (A * B) 2) (NP.<⇒≤ lt))

  exchange : ∀ x y a b → x + a ≡ y + b → b < a → x < y
  exchange x y a b e b<a = NP.+-cancelʳ-< a x y (subst (_< y + a) (sym e) (NP.+-monoʳ-< y b<a))

bias-increasing : ∀ n A B → 1 ≤ A → 1 ≤ B → 2 * (A * B) < n →
  bias-num n A B * choose (suc n) B < bias-num (suc n) A B * choose n B
bias-increasing n A B 1≤A 1≤B lt = exchange (D * C′) (D′ * C) (2 * O * C′) (2 * O′ * C) total smaller
  where
  O = odd-terms n A B
  O′ = odd-terms (suc n) A B
  C = choose n B
  C′ = choose (suc n) B
  D = bias-num n A B
  D′ = bias-num (suc n) A B
  splitC : 2 * O + D ≡ C
  splitC = NP.m+[n∸m]≡n (NP.<⇒≤ (bias-positive n A B 1≤A (A≤n n A B 1≤B lt) lt))
  splitC′ : 2 * O′ + D′ ≡ C′
  splitC′ = NP.m+[n∸m]≡n (NP.<⇒≤ (bias-positive (suc n) A B 1≤A (A≤n (suc n) A B 1≤B (NP.m<n⇒m<1+n lt)) (NP.m<n⇒m<1+n lt)))
  total : D * C′ + 2 * O * C′ ≡ D′ * C + 2 * O′ * C
  total = trans (trans (NP.+-comm (D * C′) _) (sym (NP.*-distribʳ-+ C′ (2 * O) D)))
    (trans (cong (_* C′) splitC) (trans (NP.*-comm C C′) (trans (cong (_* C) (sym splitC′))
      (trans (NP.*-distribʳ-+ C (2 * O′) D′) (NP.+-comm (2 * O′ * C) _)))))
  smaller : 2 * O′ * C < 2 * O * C′
  smaller = subst₂ _<_ (sym (NP.*-assoc 2 O′ C)) (sym (NP.*-assoc 2 O C′)) (NP.*-monoʳ-< 2 (parity-decreasing n A B 1≤A 1≤B ab≤n))
    where
    ab≤n : A * B ≤ n
    ab≤n = NP.≤-trans (NP.m≤n*m (A * B) 2) (NP.<⇒≤ lt)

------------------------------------------------------------------------
-- Corrected Theorem 6 of ePrint 2026/461.

private
  -- b_W = (n − 2w)/n does not decrease.
  w-factor : ∀ n w → 2 * w < n → (n ∸ 2 * w) * suc n ≤ (suc n ∸ 2 * w) * n
  w-factor n w lt with NP.m≤n⇒∃[o]m+o≡n (NP.<⇒≤ lt)
  ... | t , refl = subst₂ _≤_ (sym (cong (_* suc (2 * w + t)) e₁)) (sym (cong (_* (2 * w + t)) e₂))
        (subst (_≤ suc t * (2 * w + t)) refl (NP.≤-trans (NP.m≤m+n _ (2 * w)) (NP.≤-reflexive (re w t))))
    where
    e₁ : 2 * w + t ∸ 2 * w ≡ t
    e₁ = NP.m+n∸m≡n (2 * w) t
    e₂ : suc (2 * w + t) ∸ 2 * w ≡ suc t
    e₂ = trans (cong (_∸ 2 * w) (sym (NP.+-suc (2 * w) t))) (NP.m+n∸m≡n (2 * w) (suc t))
    re : ∀ w t → t * suc (2 * w + t) + 2 * w ≡ suc t * (2 * w + t)
    re = solve-∀

  w-positive : ∀ n w → 2 * w < n → 0 < (n ∸ 2 * w) * suc n
  w-positive n w lt = NP.*-mono-< (NP.m<n⇒0<n∸m lt) (s≤s z≤n)

  product : ∀ a₁ b₁ a₁′ b₁′ a₂ b₂ a₂′ b₂′ a₃ b₃ a₃′ b₃′ →
    a₁ * b₁′ < a₁′ * b₁ → a₂ * b₂′ < a₂′ * b₂ → a₃ * b₃′ ≤ a₃′ * b₃ → 0 < a₃ * b₃′ →
    (a₁ * a₂ * a₃) * (b₁′ * b₂′ * b₃′) < (a₁′ * a₂′ * a₃′) * (b₁ * b₂ * b₃)
  product a₁ b₁ a₁′ b₁′ a₂ b₂ a₂′ b₂′ a₃ b₃ a₃′ b₃′ l₁ l₂ l₃ p =
    subst₂ _<_ (sym (re a₁ b₁′ a₂ b₂′ a₃ b₃′)) (sym (re a₁′ b₁ a₂′ b₂ a₃′ b₃))
      (NP.<-≤-trans (NP.*-monoˡ-< (a₃ * b₃′) {{Data.Nat.Base.>-nonZero p}} (NP.*-mono-< l₁ l₂))
                    (NP.*-monoʳ-≤ (a₁′ * b₁ * (a₂′ * b₂)) l₃))
    where
    re : ∀ a b c d e f → (a * c * e) * (b * d * f) ≡ a * b * (c * d) * (e * f)
    re = solve-∀

-- Numerator and denominator of b_U·b_V·b_W, b_U = b(n; w_x, w_r2),
-- b_V = b(n; w_y, w_r1), b_W = 1 − 2w_e/n.
numerator denominator : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
numerator n wx wy wr1 wr2 we = bias-num n wx wr2 * bias-num n wy wr1 * (n ∸ 2 * we)
denominator n wx wy wr1 wr2 we = choose n wr2 * choose n wr1 * n

theorem-6 : ∀ n wx wy wr1 wr2 we → 1 ≤ wx → 1 ≤ wy → 1 ≤ wr1 → 1 ≤ wr2 →
  2 * (wx * wr2) < n → 2 * (wy * wr1) < n → 2 * we < n →
  numerator n wx wy wr1 wr2 we * denominator (suc n) wx wy wr1 wr2 we
    < numerator (suc n) wx wy wr1 wr2 we * denominator n wx wy wr1 wr2 we
theorem-6 n wx wy wr1 wr2 we 1≤wx 1≤wy 1≤wr1 1≤wr2 lU lV lW =
  product (bias-num n wx wr2) (choose n wr2) (bias-num (suc n) wx wr2) (choose (suc n) wr2)
          (bias-num n wy wr1) (choose n wr1) (bias-num (suc n) wy wr1) (choose (suc n) wr1)
          (n ∸ 2 * we) n (suc n ∸ 2 * we) (suc n)
    (bias-increasing n wx wr2 1≤wx 1≤wr2 lU) (bias-increasing n wy wr1 1≤wy 1≤wr1 lV)
    (w-factor n we lW) (w-positive n we lW)
