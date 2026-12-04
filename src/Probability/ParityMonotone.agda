{-# OPTIONS --safe --without-K #-}
-- Monotonicity in the length n of the hypergeometric parity
--   p̃(n; A, B) = Σ_{ℓ odd} C(A, ℓ)·C(n − A, B − ℓ) / C(n, B),
-- the probability that a uniform weight-B word of length n meets a fixed
-- weight-A word in an odd number of coordinates (`FixedWeight.odd-overlap`).
-- This is Lemma 1 / Theorem 6 of ePrint 2026/461.
--
-- `term-decreasing`: write A = ℓ + a, B = ℓ + k, n = A + k + j. The ℓ-th
-- term strictly decreases from n to n + 1 iff a·k < (j + 1)·ℓ, i.e.
-- AB < (n + 1)·ℓ, the condition in the proof of Theorem 6. It follows
-- from the two absorption identities
--   (j + 1)·C(k + j + 1, k) = (k + j + 1)·C(k + j, k)        (`absorb`)
-- applied to C(n − A, B − ℓ) and C(n, B). For n ≥ AB every term with
-- ℓ ≥ 1 decreases.
module Probability.ParityMonotone where

import Data.Nat.Base
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Nat.Combinatorics using (_C_; nCk≡nC[n∸k])
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Probability.FixedWeight using (choose; choose≡C)

-- C(n, 1) = n.
choose-1 : ∀ n → choose n 1 ≡ n
choose-1 zero = refl
choose-1 (suc n) = cong suc (choose-1 n)

-- (k + 1)·C(m + 1, k + 1) = (m + 1)·C(m, k).
absorption : ∀ m k → suc k * choose (suc m) (suc k) ≡ suc m * choose m k
absorption zero zero = refl
absorption zero (suc k) = NP.*-zeroʳ (suc (suc k))
absorption (suc m) zero = trans (NP.+-identityʳ _) (trans (choose-1 (suc (suc m))) (sym (NP.*-identityʳ (suc (suc m)))))
absorption (suc m) (suc k) =
  trans (step₁ k (choose (suc m) (suc k)) (choose (suc m) (suc (suc k))))
    (trans (cong₂ (λ p q → p + choose (suc m) (suc k) + q) (absorption m k) (absorption m (suc k)))
      (step₂ m (choose m k) (choose m (suc k))))
  where
  step₁ : ∀ k x y → suc (suc k) * (x + y) ≡ suc k * x + x + suc (suc k) * y
  step₁ = solve-∀
  step₂ : ∀ m u v → suc m * u + (u + v) + suc m * v ≡ suc (suc m) * (u + v)
  step₂ = solve-∀

-- C(a + b, a) = C(a + b, b).
symmetry : ∀ a b → choose (a + b) a ≡ choose (a + b) b
symmetry a b = trans (choose≡C (a + b) a)
  (trans (nCk≡nC[n∸k] (NP.m≤m+n a b)) (trans (cong ((a + b) C_) (NP.m+n∸m≡n a b)) (sym (choose≡C (a + b) b))))

-- (j + 1)·C(k + j + 1, k) = (k + j + 1)·C(k + j, k).
absorb : ∀ k j → suc j * choose (suc (k + j)) k ≡ suc (k + j) * choose (k + j) k
absorb k j = trans (cong (suc j *_) (trans (cong (λ n → choose n k) (sym (NP.+-suc k j))) (trans (symmetry k (suc j)) (cong (λ n → choose n (suc j)) (NP.+-suc k j)))))
  (trans (absorption (k + j) j) (cong (suc (k + j) *_) (sym (symmetry k j))))

positive : ∀ k j → 0 < choose (k + j) k
positive zero j = s≤s z≤n
positive (suc k) j = NP.<-≤-trans (positive k j) (NP.m≤m+n _ _)

-- The ℓ-th parity term C(A, ℓ)·C(n − A, B − ℓ)/C(n, B) strictly decreases
-- from n to n + 1, after cancelling C(A, ℓ); here n − A = k + j,
-- B = ℓ + k, n = (ℓ + k) + (a + j).
term-decreasing : ∀ ℓ a k j → k * a < suc j * ℓ →
  choose (suc (k + j)) k * choose ((ℓ + k) + (a + j)) (ℓ + k) < choose (k + j) k * choose (suc ((ℓ + k) + (a + j))) (ℓ + k)
term-decreasing ℓ a k j ak< = NP.*-cancelˡ-< c _ _ (subst₂ _<_ (sym left) (sym right) core)
  where
  Z = choose (suc (k + j)) k
  u = choose (k + j) k
  n = (ℓ + k) + (a + j)
  X = choose n (ℓ + k)
  Y = choose (suc n) (ℓ + k)
  c = suc j * suc (a + j)
  L₁ : suc j * Z ≡ suc (k + j) * u
  L₁ = absorb k j
  L₂ : suc (a + j) * Y ≡ suc n * X
  L₂ = absorb (ℓ + k) (a + j)
  left : c * (Z * X) ≡ (suc (a + j) * suc (k + j)) * (u * X)
  left = trans (re₁ (suc j) (suc (a + j)) Z X) (trans (cong (λ t → suc (a + j) * t * X) L₁) (re₂ (suc (a + j)) (suc (k + j)) u X))
    where
    re₁ : ∀ p q z x → p * q * (z * x) ≡ q * (p * z) * x
    re₁ = solve-∀
    re₂ : ∀ q s u x → q * (s * u) * x ≡ q * s * (u * x)
    re₂ = solve-∀
  right : c * (u * Y) ≡ (suc j * suc n) * (u * X)
  right = trans (re₁ (suc j) (suc (a + j)) u Y) (trans (cong (λ t → suc j * u * t) L₂) (re₂ (suc j) u (suc n) X))
    where
    re₁ : ∀ p q u y → p * q * (u * y) ≡ p * u * (q * y)
    re₁ = solve-∀
    re₂ : ∀ p u s x → p * u * (s * x) ≡ p * s * (u * x)
    re₂ = solve-∀
  -- (a + j + 1)(k + j + 1) + (j + 1)ℓ = (j + 1)(n + 1) + ak.
  scalar : suc (a + j) * suc (k + j) < suc j * suc n
  scalar = NP.+-cancelʳ-< (k * a) (suc (a + j) * suc (k + j)) (suc j * suc n) (subst (suc (a + j) * suc (k + j) + k * a <_) (ident ℓ a k j) (NP.+-monoʳ-< (suc (a + j) * suc (k + j)) ak<))
    where
    ident : ∀ ℓ a k j → suc (a + j) * suc (k + j) + suc j * ℓ ≡ suc j * suc ((ℓ + k) + (a + j)) + k * a
    ident = solve-∀
  core : (suc (a + j) * suc (k + j)) * (u * X) < (suc j * suc n) * (u * X)
  core = NP.*-monoˡ-< (u * X) {{Data.Nat.Base.>-nonZero (NP.*-mono-< (positive k j) (positive (ℓ + k) (a + j)))}} scalar

------------------------------------------------------------------------
-- The whole parity sum.

open import Data.Bool.Base using (Bool; true; false; if_then_else_; T)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Probability.FixedWeight using (upto; odd)

-- n·p̃(n; A, B)·C(n, B) = Σ_{ℓ ≤ B, ℓ odd} C(A, ℓ)·C(n − A, B − ℓ) (`odd-overlap`).
odd-terms : ℕ → ℕ → ℕ → ℕ
odd-terms n A B = upto (λ ℓ → if odd ℓ then choose A ℓ * choose (n ∸ A) (B ∸ ℓ) else 0) B

private
  choose-above : ∀ A ℓ → A < ℓ → choose A ℓ ≡ 0
  choose-above zero (suc ℓ) _ = refl
  choose-above (suc A) (suc ℓ) (s≤s A<ℓ) = cong₂ _+_ (choose-above A ℓ A<ℓ) (choose-above A (suc ℓ) (NP.m<n⇒m<1+n A<ℓ))

  -- (ℓ + a)(ℓ + k) = (ℓ + a) + k + R with R = l + (l + k)(l + a), ℓ = l + 1.
  expand : ∀ l a k → (suc l + a) * (suc l + k) ≡ suc l + a + k + (l + (l + k) * (l + a))
  expand = solve-∀

  Ak≤AB : ∀ l a k → suc l + a + k ≤ (suc l + a) * (suc l + k)
  Ak≤AB l a k = subst (suc l + a + k ≤_) (sym (expand l a k)) (NP.m≤m+n _ _)

  ka< : ∀ l a k j → (suc l + a) * (suc l + k) ≤ suc l + a + k + j → k * a < suc j * suc l
  ka< l a k j le = NP.<-≤-trans (s≤s (NP.≤-trans ka≤R R≤j)) (NP.m≤m*n (suc j) (suc l))
    where
    R = l + (l + k) * (l + a)
    R≤j : R ≤ j
    R≤j = NP.+-cancelˡ-≤ (suc l + a + k) R j (subst (_≤ suc l + a + k + j) (expand l a k) le)
    ka≤R : k * a ≤ R
    ka≤R = NP.≤-trans (NP.*-mono-≤ (NP.m≤n+m k l) (NP.m≤n+m a l)) (NP.m≤n+m _ l)

  -- In the cancelled form, for 1 ≤ ℓ ≤ A, B and AB ≤ n.
  cancelled : ∀ n A B ℓ → 1 ≤ ℓ → ℓ ≤ A → ℓ ≤ B → A * B ≤ n →
    choose (suc n ∸ A) (B ∸ ℓ) * choose n B < choose (n ∸ A) (B ∸ ℓ) * choose (suc n) B
  cancelled n A B (suc l) _ ℓ≤A ℓ≤B AB≤n with NP.m≤n⇒∃[o]m+o≡n ℓ≤A | NP.m≤n⇒∃[o]m+o≡n ℓ≤B
  ... | a , refl | k , refl with NP.m≤n⇒∃[o]m+o≡n (NP.≤-trans (Ak≤AB l a k) AB≤n)
  ... | j , refl =
    subst₂ (λ x y → x * choose N (ℓ + k) < y * choose (suc N) (ℓ + k)) (sym (cong₂ choose e₁ e₂)) (sym (cong₂ choose e₃ e₂))
      (subst (λ m → choose (suc (k + j)) k * choose m (ℓ + k) < choose (k + j) k * choose (suc m) (ℓ + k)) (sym eN)
        (term-decreasing ℓ a k j (ka< l a k j AB≤n)))
    where
    ℓ = suc l
    N = ℓ + a + k + j
    eN : N ≡ (ℓ + k) + (a + j)
    eN = re ℓ a k j
      where
      re : ∀ ℓ a k j → ℓ + a + k + j ≡ ℓ + k + (a + j)
      re = solve-∀
    split : N ≡ (ℓ + a) + (k + j)
    split = NP.+-assoc (ℓ + a) k j
    e₁ : suc N ∸ (ℓ + a) ≡ suc (k + j)
    e₁ = trans (cong (_∸ (ℓ + a)) (trans (cong suc split) (sym (NP.+-suc (ℓ + a) (k + j))))) (NP.m+n∸m≡n (ℓ + a) (suc (k + j)))
    e₂ : ℓ + k ∸ ℓ ≡ k
    e₂ = NP.m+n∸m≡n ℓ k
    e₃ : N ∸ (ℓ + a) ≡ k + j
    e₃ = trans (cong (_∸ (ℓ + a)) split) (NP.m+n∸m≡n (ℓ + a) (k + j))

  upto-* : ∀ (g : ℕ → ℕ) c b → upto g b * c ≡ upto (λ ℓ → g ℓ * c) b
  upto-* g c zero = refl
  upto-* g c (suc b) = trans (NP.*-distribʳ-+ c (upto g b) (g (suc b))) (cong (_+ g (suc b) * c) (upto-* g c b))

  upto-mono : ∀ {g h : ℕ → ℕ} b → (∀ ℓ → ℓ ≤ b → g ℓ ≤ h ℓ) → upto g b ≤ upto h b
  upto-mono zero le = le 0 z≤n
  upto-mono (suc b) le = NP.+-mono-≤ (upto-mono b (λ ℓ ℓ≤b → le ℓ (NP.m≤n⇒m≤1+n ℓ≤b))) (le (suc b) NP.≤-refl)

  upto-strict : ∀ {g h : ℕ → ℕ} b i → i ≤ b → (∀ ℓ → ℓ ≤ b → g ℓ ≤ h ℓ) → g i < h i → upto g b < upto h b
  upto-strict zero zero _ le lt = lt
  upto-strict (suc b) i i≤ le lt with NP.m≤n⇒m<n∨m≡n i≤
  ... | inj₁ (s≤s i≤b) = NP.+-mono-<-≤ (upto-strict b i i≤b (λ ℓ ℓ≤b → le ℓ (NP.m≤n⇒m≤1+n ℓ≤b)) lt) (le (suc b) NP.≤-refl)
  ... | inj₂ refl = NP.+-mono-≤-< (upto-mono b (λ ℓ ℓ≤b → le ℓ (NP.m≤n⇒m≤1+n ℓ≤b))) lt


  module Terms (n A B : ℕ) (AB≤n : A * B ≤ n) where
    t : ℕ → ℕ → ℕ
    t m ℓ = if odd ℓ then choose A ℓ * choose (m ∸ A) (B ∸ ℓ) else 0

    scaled : ∀ ℓ → 1 ≤ ℓ → ℓ ≤ A → ℓ ≤ B →
      choose A ℓ * choose (suc n ∸ A) (B ∸ ℓ) * choose n B < choose A ℓ * choose (n ∸ A) (B ∸ ℓ) * choose (suc n) B
    scaled ℓ 1≤ℓ ℓ≤A ℓ≤B = subst₂ _<_ (sym (NP.*-assoc (choose A ℓ) _ _)) (sym (NP.*-assoc (choose A ℓ) _ _))
      (NP.*-monoʳ-< (choose A ℓ) {{Data.Nat.Base.>-nonZero (pos A ℓ ℓ≤A)}} (cancelled n A B ℓ 1≤ℓ ℓ≤A ℓ≤B AB≤n))
      where
      pos : ∀ A ℓ → ℓ ≤ A → 0 < choose A ℓ
      pos A ℓ ℓ≤A with NP.m≤n⇒∃[o]m+o≡n ℓ≤A
      ... | o , refl = positive ℓ o

    weak : ∀ ℓ → ℓ ≤ B → t (suc n) ℓ * choose n B ≤ t n ℓ * choose (suc n) B
    weak zero _ = z≤n
    weak (suc l) ℓ≤B with odd (suc l)
    ... | false = z≤n
    ... | true with suc l Data.Nat.Base.≤ᵇ A in le
    ...   | true = NP.<⇒≤ (scaled (suc l) (s≤s z≤n) (NP.≤ᵇ⇒≤ (suc l) A (subst T (sym le) _)) ℓ≤B)
    ...   | false = NP.≤-reflexive (trans (cong (λ x → x * choose (suc n ∸ A) (B ∸ suc l) * choose n B) zero₁) (sym (cong (λ x → x * choose (n ∸ A) (B ∸ suc l) * choose (suc n) B) zero₁)))
      where
      zero₁ : choose A (suc l) ≡ 0
      zero₁ = choose-above A (suc l) (NP.≰⇒> (λ ℓ≤A → subst T le (NP.≤⇒≤ᵇ ℓ≤A)))

-- Corrected Theorem 6 of ePrint 2026/461 for one factor: if 1 ≤ A, 1 ≤ B
-- and AB ≤ n, then p̃(n + 1; A, B) < p̃(n; A, B), i.e.
--   odd-terms (n + 1)·C(n, B) < odd-terms n·C(n + 1, B).
parity-decreasing : ∀ n A B → 1 ≤ A → 1 ≤ B → A * B ≤ n →
  odd-terms (suc n) A B * choose n B < odd-terms n A B * choose (suc n) B
parity-decreasing n A B 1≤A 1≤B AB≤n =
  subst₂ _<_ (sym (upto-* (t (suc n)) (choose n B) B)) (sym (upto-* (t n) (choose (suc n) B) B))
    (upto-strict B 1 1≤B weak (scaled 1 (s≤s z≤n) 1≤A 1≤B))
  where open Terms n A B AB≤n

-- The condition AB ≤ n cannot be weakened to n ≥ A + B: for A = 2, B = 4,
-- p̃(7) = 20/35 > p̃(6) = 8/15.
increases-6 : odd-terms 6 2 4 * choose 7 4 < odd-terms 7 2 4 * choose 6 4
increases-6 = NP.<ᵇ⇒< (8 * 35) (20 * 15) _

-- An instance of `parity-decreasing`: A = 2, B = 4, n = 8.
decreases-8 : odd-terms 9 2 4 * choose 8 4 < odd-terms 8 2 4 * choose 9 4
decreases-8 = parity-decreasing 8 2 4 (s≤s z≤n) (s≤s z≤n) (NP.≤ᵇ⇒≤ 8 8 _)
