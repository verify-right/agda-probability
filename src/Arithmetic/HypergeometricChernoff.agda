{-# OPTIONS --safe --without-K #-}
-- Chernoff-type bounds for sampling without replacement, in integer form.
--
-- Model.  A sample is a binary vector v of weight A (a set of A positions of Fin N).  Positions
-- marked by S : Vector N are the "marked objects"; M = weight S.  The number of marked positions in
-- the sample is X = common S v.  `sampled S A f` is the sum of f(X) over all C(N,A) samples (the
-- unnormalised expectation); probabilities are ratios to `sampled S A (λ _ → 1) = C(N,A)`.
-- The count of samples with X = x is C(M,x)·C(N−M,A−x) (Probability.FixedWeight.overlap-count, used
-- through weighted-overlap).
--
-- Results (ℕ only; every statement is multiplied out, no division, no exp/log).  With p = M/N and
-- z = u/v for naturals u, v:
--   factorial-moment-bound  E[C(X,r)] ≤ C(A,r) p^r         as  Σ C(x,r)·N^r ≤ C(A,r)·M^r·C(N,A)
--   mgf-bound               E[(1+z)^X] ≤ (1+pz)^A          as  Σ (v+u)^x v^(A−x)·N^A ≤ (M u + N v)^A·C(N,A)
--   upper-tail              P(X ≥ m)(1+z)^m ≤ (1+pz)^A     (Markov applied to the mgf)
--   lower-tail              P(X ≤ m)(1+z)^(A−m) ≤ (1+qz)^A, q = (N−M)/N  (apply upper-tail to the complement)
-- The factorial-moment bound is the comparison of (M)_r/(N)_r with (M/N)^r (Hoeffding 1963, Thm 4,
-- sampling without replacement is dominated by sampling with replacement in convex order; here only
-- the moment-generating-function consequence is proved, by expansion in binomial moments).
-- Hoeffding, "Probability inequalities for sums of bounded random variables", JASA 58 (1963) 13–30.
module Arithmetic.HypergeometricChernoff where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; z≤n; s≤s; _≡ᵇ_; _≤ᵇ_; _!; >-nonZero)
import Data.Nat.Properties as NP
import Data.Bool.Base as Bool
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Unit.Base using (tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (∃; _,_)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as F
open import Data.Nat.Combinatorics using (_C_)
open import Relation.Binary.PropositionalEquality
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Algebra.Bundles using (CommutativeSemiring)
import Algebra.Properties.CommutativeSemiring.Binomial NP.+-*-commutativeSemiring as B
import Algebra.Definitions.RawSemiring (CommutativeSemiring.rawSemiring NP.+-*-commutativeSemiring) as Raw
import Algebra.BoundedSum as Bounded
open Bounded using (IsSum)
open import Probability.FixedWeight using
  (Vector; weight; zeros; common; vectors; choose; choose≡C; total; upto; total-cong; weighted-overlap
  ; overlap-vandermonde; upto-suc-shift; choose-above)
open import Probability.WordMoments using (weight-zeros)
open import Probability.HypergeometricMoments using (overlap-binomial-moment-general)
open import Probability.SliceMoments using (ff; choose-factorial; ff-tail; choose-incidence)

------------------------------------------------------------------------
-- Finite sums Σ_{j≤b} (Probability.FixedWeight.upto).  They are the sums over j < b+1, so their laws are
-- those of Algebra.BoundedSum.

private
  below : ℕ → (ℕ → ℕ) → ℕ
  below zero    f = 0
  below (suc b) f = upto f b

  below-sum : IsSum NP.+-0-monoid below
  below-sum = record { at-zero = λ _ → refl ; at-suc = λ { zero f → refl ; (suc b) f → refl } }

  module Σ = Bounded.CommutativeLaws NP.+-0-commutativeMonoid below-sum

upto-cong : ∀ {f g : ℕ → ℕ} b → (∀ j → j ≤ b → f j ≡ g j) → upto f b ≡ upto g b
upto-cong b e = Σ.cong (suc b) (λ j j<1+b → e j (NP.≤-pred j<1+b))

upto-mono : ∀ {f g : ℕ → ℕ} b → (∀ j → j ≤ b → f j ≤ g j) → upto f b ≤ upto g b
upto-mono b e = Bounded.related NP.+-0-monoid NP.+-0-monoid below-sum below-sum _≤_
  (λ { refl refl h → h }) z≤n NP.+-mono-≤ (suc b) (λ j j<1+b → e j (NP.≤-pred j<1+b))

upto-zero : ∀ {f : ℕ → ℕ} b → (∀ j → j ≤ b → f j ≡ 0) → upto f b ≡ 0
upto-zero b e = Σ.vanishes (suc b) (λ j j<1+b → e j (NP.≤-pred j<1+b))

upto-add : ∀ (f g : ℕ → ℕ) b → upto (λ j → f j + g j) b ≡ upto f b + upto g b
upto-add f g b = Σ.∙-homo (suc b) f g

upto-scale : ∀ k (f : ℕ → ℕ) b → upto (λ j → k * f j) b ≡ k * upto f b
upto-scale k f b = Bounded.related NP.+-0-monoid NP.+-0-monoid below-sum below-sum (λ x y → x ≡ k * y)
  (λ { refl refl h → h }) (sym (NP.*-zeroʳ k)) (λ p q → trans (cong₂ _+_ p q) (sym (NP.*-distribˡ-+ k _ _)))
  (suc b) (λ _ _ → refl)

-- Σ_{j≤B} Σ_{r≤A} g j r = Σ_{r≤A} Σ_{j≤B} g j r.
upto-swap : ∀ (g : ℕ → ℕ → ℕ) A B → upto (λ j → upto (g j) A) B ≡ upto (λ r → upto (λ j → g j r) B) A
upto-swap g A B = Σ.swap (suc B) (suc A) g

------------------------------------------------------------------------
-- Binomial theorem in the form Σ_{r≤m} C(x,r) u^r v^(m−r)

private
  ×≡* : ∀ n x → n Raw.× x ≡ n * x
  ×≡* zero x = refl
  ×≡* (suc n) x = cong (x +_) (×≡* n x)

  ^≡ : ∀ x n → x Raw.^ n ≡ x ^ n
  ^≡ x zero = refl
  ^≡ x (suc n) = cong (x *_) (^≡ x n)

  sum≡upto : ∀ n (t : Fin (suc n) → ℕ) (g : ℕ → ℕ) → (∀ k → t k ≡ g (toℕ k)) → Raw.sum t ≡ upto g n
  sum≡upto zero t g e = trans (NP.+-identityʳ _) (e F.zero)
  sum≡upto (suc n) t g e = trans (cong₂ _+_ (e F.zero) (sum≡upto n (λ k → t (F.suc k)) (λ j → g (suc j)) (λ k → e (F.suc k))))
    (sym (upto-suc-shift g n))

  term-value : ∀ u v m (k : Fin (suc m)) → B.binomialTerm u v m k ≡ choose m (toℕ k) * (u ^ toℕ k * v ^ (m ∸ toℕ k))
  term-value u v m k = trans (×≡* (m C toℕ k) _)
    (trans (cong ((m C toℕ k) *_) (cong₂ _*_ (^≡ u (toℕ k)) (^≡ v (m ∸ toℕ k))))
      (cong (_* (u ^ toℕ k * v ^ (m ∸ toℕ k))) (sym (choose≡C m (toℕ k)))))

-- (u+v)^m = Σ_{r≤m} C(m,r) u^r v^(m−r)   (stdlib Binomial.theorem, restated with `upto`).
binomial : ∀ m u v → upto (λ r → choose m r * (u ^ r * v ^ (m ∸ r))) m ≡ (u + v) ^ m
binomial m u v = trans (sym (sum≡upto m (B.binomialTerm u v m) (λ r → choose m r * (u ^ r * v ^ (m ∸ r))) (term-value u v m)))
  (trans (sym (B.theorem m u v)) (^≡ (u + v) m))

private
  shuffle₁ : ∀ a b c → c * (a * b) ≡ a * (c * b)
  shuffle₁ = solve-∀

-- (u+v)^x · v^k = Σ_{r≤x+k} C(x,r) u^r v^(x+k−r): terms with r > x vanish.
expand-aux : ∀ x k u v → upto (λ r → choose x r * (u ^ r * v ^ ((x + k) ∸ r))) (x + k) ≡ (u + v) ^ x * v ^ k
expand-aux x zero u v rewrite NP.+-identityʳ x = trans (binomial x u v) (sym (NP.*-identityʳ _))
expand-aux x (suc k) u v rewrite NP.+-suc x k =
  trans (cong₂ _+_ (upto-cong (x + k) pointwise) last-zero)
    (trans (NP.+-identityʳ _)
      (trans (upto-scale v (λ r → choose x r * (u ^ r * v ^ ((x + k) ∸ r))) (x + k))
        (trans (cong (v *_) (expand-aux x k u v)) (shuffle₁ ((u + v) ^ x) (v ^ k) v))))
  where
  last-zero : choose x (suc (x + k)) * (u ^ suc (x + k) * v ^ (suc (x + k) ∸ suc (x + k))) ≡ 0
  last-zero = cong (_* (u ^ suc (x + k) * v ^ (suc (x + k) ∸ suc (x + k)))) (choose-above x (suc (x + k)) (s≤s (NP.m≤m+n x k)))
  pointwise : ∀ r → r ≤ x + k →
    choose x r * (u ^ r * v ^ (suc (x + k) ∸ r)) ≡ v * (choose x r * (u ^ r * v ^ ((x + k) ∸ r)))
  pointwise r le rewrite NP.+-∸-assoc 1 le = reshape (choose x r) (u ^ r) v (v ^ ((x + k) ∸ r))
    where
    reshape : ∀ a b c d → a * (b * (c * d)) ≡ c * (a * (b * d))
    reshape = solve-∀

-- For j ≤ m: (u+v)^j · v^(m−j) = Σ_{r≤m} C(j,r) u^r v^(m−r).
expand : ∀ j m u v → j ≤ m → upto (λ r → choose j r * (u ^ r * v ^ (m ∸ r))) m ≡ (u + v) ^ j * v ^ (m ∸ j)
expand j m u v le with NP.m≤n⇒∃[o]m+o≡n le
... | k , refl = trans (expand-aux j k u v) (cong (λ e → (u + v) ^ j * v ^ e) (sym (NP.m+n∸m≡n j k)))

------------------------------------------------------------------------
-- (M)_r / (N)_r ≤ (M/N)^r, multiplied out

-- (M−r)·N ≤ (N−r)·M for M ≤ N.
step : ∀ M N r → M ≤ N → (M ∸ r) * N ≤ (N ∸ r) * M
step M N r M≤N with NP.≤-total r M
... | inj₂ M≤r = NP.≤-trans (NP.≤-reflexive (cong (_* N) (NP.m≤n⇒m∸n≡0 M≤r))) z≤n
... | inj₁ r≤M with NP.m≤n⇒∃[o]m+o≡n r≤M
...   | m , refl with NP.m≤n⇒∃[o]m+o≡n M≤N
...     | d , refl rewrite NP.m+n∸m≡n r m | NP.+-assoc r m d | NP.m+n∸m≡n r (m + d) =
  subst (m * (r + (m + d)) ≤_) (sym (eq r m d)) (NP.m≤m+n _ (d * r))
  where
  eq : ∀ r m d → (m + d) * (r + m) ≡ m * (r + (m + d)) + d * r
  eq = solve-∀

-- (M)_r · N^r ≤ (N)_r · M^r for M ≤ N  (falling factorials (x)_r = x(x−1)⋯(x−r+1), zero for r > x).
falling-ratio : ∀ M N r → M ≤ N → ff M r * N ^ r ≤ ff N r * M ^ r
falling-ratio M N zero M≤N = NP.≤-refl
falling-ratio M N (suc r) M≤N = subst₂ _≤_ (sym lhs) (sym rhs)
  (NP.*-mono-≤ (falling-ratio M N r M≤N) (step M N r M≤N))
  where
  reshape : ∀ f n p m → (f * m) * (n * p) ≡ (f * p) * (m * n)
  reshape = solve-∀
  lhs : ff M (suc r) * N ^ suc r ≡ (ff M r * N ^ r) * ((M ∸ r) * N)
  lhs = trans (cong (λ e → e * N ^ suc r) (ff-tail M r)) (reshape (ff M r) N (N ^ r) (M ∸ r))
  rhs : ff N (suc r) * M ^ suc r ≡ (ff N r * M ^ r) * ((N ∸ r) * M)
  rhs = trans (cong (λ e → e * M ^ suc r) (ff-tail N r)) (reshape (ff N r) M (M ^ r) (N ∸ r))

-- C(M,r)·N^r ≤ C(N,r)·M^r for M ≤ N.
choose-ratio : ∀ M N r → M ≤ N → choose M r * N ^ r ≤ choose N r * M ^ r
choose-ratio M N r M≤N = NP.*-cancelʳ-≤ _ _ (r !) {{r NP.!≢0}}
  (subst₂ _≤_ (sym (lhs M N)) (sym (lhs N M))
    (subst₂ _≤_ (cong (_* N ^ r) (sym (choose-factorial M r))) (cong (_* M ^ r) (sym (choose-factorial N r)))
      (falling-ratio M N r M≤N)))
  where
  reshape : ∀ c p f → (c * p) * f ≡ (c * f) * p
  reshape = solve-∀
  lhs : ∀ X Y → (choose X r * Y ^ r) * (r !) ≡ (choose X r * (r !)) * Y ^ r
  lhs X Y = reshape (choose X r) (Y ^ r) (r !)

------------------------------------------------------------------------
-- The sampling model

-- Σ over all weight-A vectors v of f(|S ∧ v|).
sampled : ∀ {N} → Vector N → ℕ → (ℕ → ℕ) → ℕ
sampled {N} S A f = total (λ v → if weight v ≡ᵇ A then f (common S v) else 0) (vectors N)

-- Number of samples with X = j: C(M,j)·C(N−M,A−j).
law : ∀ {N} → Vector N → ℕ → ℕ → ℕ
law S A j = choose (weight S) j * choose (zeros S) (A ∸ j)

-- sampled is the sum over the hypergeometric histogram.
sampled-histogram : ∀ {N} (S : Vector N) A f → sampled S A f ≡ upto (λ j → f j * law S A j) A
sampled-histogram S A f = weighted-overlap S A f

-- The sample space has C(N,A) points.
sample-count : ∀ {N} (S : Vector N) A → sampled S A (λ _ → 1) ≡ choose N A
sample-count S A = trans (sampled-histogram S A (λ _ → 1))
  (trans (upto-cong A (λ j _ → NP.*-identityˡ (law S A j))) (overlap-vandermonde S A))

weight≤ : ∀ {N} (S : Vector N) → weight S ≤ N
weight≤ S = NP.≤-trans (NP.m≤m+n _ (zeros S)) (NP.≤-reflexive (weight-zeros S))

-- Exact factorial moment: Σ C(x,r) = C(M,r)·C(N−r,t) for A = r+t.
factorial-moment : ∀ {N} (S : Vector N) r t →
  sampled S (r + t) (λ x → choose x r) ≡ choose (weight S) r * choose (N ∸ r) t
factorial-moment S r t = overlap-binomial-moment-general S r t

-- For r > A both sides of the factorial-moment bound vanish.
factorial-moment-above : ∀ {N} (S : Vector N) A r → A < r → sampled S A (λ x → choose x r) ≡ 0
factorial-moment-above S A r A<r = trans (sampled-histogram S A (λ x → choose x r))
  (upto-zero A (λ j j≤A → cong (_* law S A j) (choose-above j r (NP.≤-<-trans j≤A A<r))))

-- E[C(X,r)] ≤ C(A,r)·p^r, p = M/N, multiplied out: Σ C(x,r)·N^r ≤ C(A,r)·M^r·C(N,A).
-- No division and no hypothesis on r: for r > A the left side is 0.
factorial-moment-bound : ∀ {N} (S : Vector N) A r →
  sampled S A (λ x → choose x r) * N ^ r ≤ choose A r * weight S ^ r * choose N A
factorial-moment-bound {N} S A r with NP.≤-<-connex r A
... | inj₂ A<r = NP.≤-trans (NP.≤-reflexive (cong (_* N ^ r) (factorial-moment-above S A r A<r))) z≤n
... | inj₁ r≤A with NP.m≤n⇒∃[o]m+o≡n r≤A
...   | t , refl = NP.≤-trans (NP.≤-reflexive (cong (_* N ^ r) (factorial-moment S r t)))
  (NP.≤-trans (NP.≤-reflexive (reshape₁ (choose (weight S) r) (choose (N ∸ r) t) (N ^ r)))
    (NP.≤-trans (NP.*-monoˡ-≤ (choose (N ∸ r) t) (choose-ratio (weight S) N r (weight≤ S)))
      (NP.≤-reflexive (eq3 (choose N r) (choose (N ∸ r) t) (weight S ^ r) (choose N (r + t)) (choose (r + t) r) incidence))))
  where
  reshape₁ : ∀ a b c → (a * b) * c ≡ (a * c) * b
  reshape₁ = solve-∀
  eq3 : ∀ X Y P Z W → X * Y ≡ Z * W → (X * P) * Y ≡ (W * P) * Z
  eq3 X Y P Z W e = trans (to X Y P) (trans (cong (P *_) e) (from P Z W))
    where
    to : ∀ X Y P → (X * P) * Y ≡ P * (X * Y)
    to = solve-∀
    from : ∀ P Z W → P * (Z * W) ≡ (W * P) * Z
    from = solve-∀
  incidence : choose N r * choose (N ∸ r) t ≡ choose N (r + t) * choose (r + t) r
  incidence = sym (trans (choose-incidence N (r + t) r (NP.m≤m+n r t))
    (cong (λ e → choose N r * choose (N ∸ r) e) (NP.m+n∸m≡n r t)))

------------------------------------------------------------------------
-- Moment generating function

-- Termwise bound used by mgf-bound, for the r-th binomial moment.
private
  term-bound : ∀ {N} (S : Vector N) A r u v → r ≤ A →
    ((u ^ r * v ^ (A ∸ r)) * sampled S A (λ x → choose x r)) * N ^ A ≤
    choose N A * (choose A r * ((weight S * u) ^ r * (N * v) ^ (A ∸ r)))
  term-bound {N} S A r u v r≤A = NP.≤-trans (NP.≤-reflexive split)
    (NP.≤-trans (NP.*-monoʳ-≤ (u ^ r * v ^ (A ∸ r) * N ^ (A ∸ r)) (factorial-moment-bound S A r))
      (NP.≤-reflexive (final (weight S) u v N (choose A r) (choose N A) (u ^ r) (v ^ (A ∸ r)) (N ^ (A ∸ r)) (weight S ^ r)
        ((weight S * u) ^ r) ((N * v) ^ (A ∸ r)) (NP.^-distribʳ-* r (weight S) u) (NP.^-distribʳ-* (A ∸ r) N v))))
    where
    W = sampled S A (λ x → choose x r)
    npow : N ^ A ≡ N ^ r * N ^ (A ∸ r)
    npow = trans (cong (N ^_) (sym (NP.m+[n∸m]≡n r≤A))) (NP.^-distribˡ-+-* N r (A ∸ r))
    split : ((u ^ r * v ^ (A ∸ r)) * W) * N ^ A ≡ (u ^ r * v ^ (A ∸ r) * N ^ (A ∸ r)) * (W * N ^ r)
    split = trans (cong (((u ^ r * v ^ (A ∸ r)) * W) *_) npow) (shape (u ^ r * v ^ (A ∸ r)) W (N ^ r) (N ^ (A ∸ r)))
      where
      shape : ∀ c w p q → (c * w) * (p * q) ≡ (c * q) * (w * p)
      shape = solve-∀
    final : ∀ M u v N CAr CNA P Q X Mr Mu Nv → Mu ≡ Mr * P → Nv ≡ X * Q →
      (P * Q * X) * (CAr * Mr * CNA) ≡ CNA * (CAr * (Mu * Nv))
    final M u v N CAr CNA P Q X Mr Mu Nv refl refl = arr P Q X CAr Mr CNA
      where
      arr : ∀ P Q X C Mr Cn → (P * Q * X) * (C * Mr * Cn) ≡ Cn * (C * ((Mr * P) * (X * Q)))
      arr = solve-∀

-- E[(1+z)^X] ≤ (1+pz)^A, z = u/v, p = M/N, multiplied out by v^A·N^A:
--   Σ_x (u+v)^x · v^(A−x) · N^A ≤ (M·u + N·v)^A · C(N,A).
mgf-bound : ∀ {N} (S : Vector N) A u v →
  sampled S A (λ x → (u + v) ^ x * v ^ (A ∸ x)) * N ^ A ≤ (weight S * u + N * v) ^ A * choose N A
mgf-bound {N} S A u v = NP.≤-trans (NP.≤-reflexive (cong (_* N ^ A) expansion))
  (NP.≤-trans (NP.≤-reflexive (sym (upto-scaleʳ (λ r → c r * W r) A (N ^ A))))
    (NP.≤-trans (upto-mono A (λ r r≤A → term-bound S A r u v r≤A))
      (NP.≤-reflexive (trans (upto-scale (choose N A) (λ r → choose A r * ((weight S * u) ^ r * (N * v) ^ (A ∸ r))) A)
        (trans (cong (choose N A *_) (binomial A (weight S * u) (N * v))) (NP.*-comm (choose N A) _))))))
  where
  c : ℕ → ℕ
  c r = u ^ r * v ^ (A ∸ r)
  W : ℕ → ℕ
  W r = sampled S A (λ x → choose x r)
  upto-scaleʳ : ∀ (f : ℕ → ℕ) b k → upto (λ j → f j * k) b ≡ upto f b * k
  upto-scaleʳ f b k = trans (upto-cong b (λ j _ → NP.*-comm (f j) k)) (trans (upto-scale k f b) (NP.*-comm k (upto f b)))
  inner : ∀ j → j ≤ A → ((u + v) ^ j * v ^ (A ∸ j)) * law S A j ≡ upto (λ r → c r * (choose j r * law S A j)) A
  inner j j≤A = trans (cong (_* law S A j) (sym (expand j A u v j≤A)))
    (trans (sym (upto-scaleʳ (λ r → choose j r * c r) A (law S A j)))
      (upto-cong A (λ r _ → arr (choose j r) (c r) (law S A j))))
    where
    arr : ∀ a b l → (a * b) * l ≡ b * (a * l)
    arr = solve-∀
  expansion : sampled S A (λ x → (u + v) ^ x * v ^ (A ∸ x)) ≡ upto (λ r → c r * W r) A
  expansion = trans (sampled-histogram S A (λ x → (u + v) ^ x * v ^ (A ∸ x)))
    (trans (upto-cong {λ j → ((u + v) ^ j * v ^ (A ∸ j)) * law S A j} {λ j → upto (λ r → c r * (choose j r * law S A j)) A} A inner)
      (trans (upto-swap (λ j r → c r * (choose j r * law S A j)) A A)
        (upto-cong A (λ r _ → trans (upto-scale (c r) (λ j → choose j r * law S A j) A)
          (cong (c r *_) (sym (sampled-histogram S A (λ x → choose x r))))))))

-- Domination form of the Chernoff method: if f(x)·K ≤ (u+v)^x v^(A−x) for 0 ≤ x ≤ A, then
-- Σ f(x) · K · N^A ≤ (M·u + N·v)^A · C(N,A).
mgf-dominates : ∀ {N} (S : Vector N) A (f : ℕ → ℕ) K u v →
  (∀ x → x ≤ A → f x * K ≤ (u + v) ^ x * v ^ (A ∸ x)) →
  (sampled S A f * K) * N ^ A ≤ (weight S * u + N * v) ^ A * choose N A
mgf-dominates S A f K u v dom = NP.≤-trans (NP.*-monoˡ-≤ (_ ^ A) first) (mgf-bound S A u v)
  where
  scaleʳ : ∀ (g : ℕ → ℕ) b k → upto g b * k ≡ upto (λ j → g j * k) b
  scaleʳ g b k = trans (NP.*-comm (upto g b) k) (trans (sym (upto-scale k g b))
    (upto-cong b (λ j _ → NP.*-comm k (g j))))
  arr : ∀ a l k → (a * l) * k ≡ (a * k) * l
  arr = solve-∀
  first : sampled S A f * K ≤ sampled S A (λ x → (u + v) ^ x * v ^ (A ∸ x))
  first = NP.≤-trans (NP.≤-reflexive (cong (_* K) (sampled-histogram S A f)))
    (NP.≤-trans (NP.≤-reflexive (scaleʳ (λ j → f j * law S A j) A K))
      (NP.≤-trans (upto-mono A (λ j j≤A → NP.≤-trans (NP.≤-reflexive (arr (f j) (law S A j) K))
          (NP.*-monoˡ-≤ (law S A j) (dom j j≤A))))
        (NP.≤-reflexive (sym (sampled-histogram S A (λ x → (u + v) ^ x * v ^ (A ∸ x)))))))

-- Markov: for m ≤ x ≤ A, (u+v)^m v^(A−m) ≤ (u+v)^x v^(A−x).
tail-pointwise : ∀ m x A u v → m ≤ x → x ≤ A → (u + v) ^ m * v ^ (A ∸ m) ≤ (u + v) ^ x * v ^ (A ∸ x)
tail-pointwise m x A u v m≤x x≤A with NP.m≤n⇒∃[o]m+o≡n m≤x
... | d , refl with NP.m≤n⇒∃[o]m+o≡n x≤A
...   | e , refl rewrite NP.m+n∸m≡n (m + d) e | NP.+-assoc m d e | NP.m+n∸m≡n m (d + e)
                       | NP.^-distribˡ-+-* (u + v) m d | NP.^-distribˡ-+-* v d e =
  NP.≤-trans (NP.≤-reflexive (regroup ((u + v) ^ m) (v ^ d) (v ^ e)))
    (NP.*-mono-≤ (NP.*-monoʳ-≤ ((u + v) ^ m) (NP.^-monoˡ-≤ d (NP.m≤n+m v u))) (NP.≤-refl {v ^ e}))
  where
  regroup : ∀ a b c → a * (b * c) ≡ (a * b) * c
  regroup = solve-∀

-- P(X ≥ m) · (1+z)^m ≤ (1+pz)^A, z = u/v, p = M/N, multiplied out:
--   #{samples with X ≥ m} · ((u+v)^m · v^(A−m)) · N^A ≤ (M·u + N·v)^A · C(N,A).
-- For m > A the count is 0.
upper-tail : ∀ {N} (S : Vector N) A m u v →
  (sampled S A (λ x → if m ≤ᵇ x then 1 else 0) * ((u + v) ^ m * v ^ (A ∸ m))) * N ^ A ≤
  (weight S * u + N * v) ^ A * choose N A
upper-tail S A m u v = mgf-dominates S A (λ x → if m ≤ᵇ x then 1 else 0) ((u + v) ^ m * v ^ (A ∸ m)) u v pt
  where
  pt : ∀ x → x ≤ A → (if m ≤ᵇ x then 1 else 0) * ((u + v) ^ m * v ^ (A ∸ m)) ≤ (u + v) ^ x * v ^ (A ∸ x)
  pt x x≤A with m ≤ᵇ x in eq
  ... | true = NP.≤-trans (NP.≤-reflexive (NP.*-identityˡ _)) (tail-pointwise m x A u v (NP.≤ᵇ⇒≤ m x (subst Bool.T (sym eq) tt)) x≤A)
  ... | false = z≤n

------------------------------------------------------------------------
-- Lower tail: X ↦ A − X is the number of unmarked positions in the sample

-- The complementary marking.
neg : ∀ {N} → Vector N → Vector N
neg S i = not (S i)

private
  weight-neg : ∀ {N} (S : Vector N) → weight (neg S) ≡ zeros S
  weight-neg {zero} S = refl
  weight-neg {suc N} S = step-neg (S F.zero) (weight-neg (λ i → S (F.suc i)))
    where
    step-neg : ∀ s {x y} → x ≡ y → (if not s then 1 else 0) + x ≡ (if s then 0 else 1) + y
    step-neg true e = e
    step-neg false e = cong suc e

  -- |S ∧ v| + |¬S ∧ v| = |v|.
  split-common : ∀ {N} (S v : Vector N) → common S v + common (neg S) v ≡ weight v
  split-common {zero} S v = refl
  split-common {suc N} S v = step-split (S F.zero) (v F.zero) (split-common (λ i → S (F.suc i)) (λ i → v (F.suc i)))
    where
    step-split : ∀ s b {x y z} → x + y ≡ z →
      ((if s ∧ b then 1 else 0) + x) + ((if not s ∧ b then 1 else 0) + y) ≡ (if b then 1 else 0) + z
    step-split true true e = cong suc e
    step-split false true e = trans (NP.+-suc _ _) (cong suc e)
    step-split true false e = e
    step-split false false e = e

  if-cong : ∀ (c : Bool) {x y : ℕ} → (c ≡ true → x ≡ y) → (if c then x else 0) ≡ (if c then y else 0)
  if-cong true e = e refl
  if-cong false e = refl

-- Sampling and counting the unmarked positions instead: X = A − Y.
complement : ∀ {N} (S : Vector N) A (f : ℕ → ℕ) → sampled S A f ≡ sampled (neg S) A (λ y → f (A ∸ y))
complement {N} S A f = total-cong (λ v → if-cong (weight v ≡ᵇ A) (λ eq → cong f (pt v (NP.≡ᵇ⇒≡ _ _ (subst Bool.T (sym eq) tt))))) (vectors N)
  where
  pt : ∀ v → weight v ≡ A → common S v ≡ A ∸ common (neg S) v
  pt v w = trans (sym (NP.m+n∸n≡m (common S v) (common (neg S) v)))
    (cong (_∸ common (neg S) v) (trans (split-common S v) w))

-- P(X ≤ m) · (1+z)^(A−m) ≤ (1+qz)^A for m ≤ A, q = (N−M)/N, z = u/v:
--   #{samples with X ≤ m} · ((u+v)^(A−m) · v^m) · N^A ≤ ((N−M)·u + N·v)^A · C(N,A).
lower-tail : ∀ {N} (S : Vector N) A m u v → m ≤ A →
  (sampled S A (λ x → if x ≤ᵇ m then 1 else 0) * ((u + v) ^ (A ∸ m) * v ^ m)) * N ^ A ≤
  (zeros S * u + N * v) ^ A * choose N A
lower-tail {N} S A m u v m≤A = subst₂ (λ a b → (a * ((u + v) ^ (A ∸ m) * v ^ m)) * N ^ A ≤ (b * u + N * v) ^ A * choose N A)
  (sym (complement S A (λ x → if x ≤ᵇ m then 1 else 0))) (weight-neg S)
  (mgf-dominates (neg S) A (λ y → if (A ∸ y) ≤ᵇ m then 1 else 0) ((u + v) ^ (A ∸ m) * v ^ m) u v pt)
  where
  pt : ∀ y → y ≤ A → (if (A ∸ y) ≤ᵇ m then 1 else 0) * ((u + v) ^ (A ∸ m) * v ^ m) ≤ (u + v) ^ y * v ^ (A ∸ y)
  pt y y≤A with (A ∸ y) ≤ᵇ m in eq
  ... | false = z≤n
  ... | true = NP.≤-trans (NP.≤-reflexive (NP.*-identityˡ _))
    (subst (λ e → (u + v) ^ (A ∸ m) * v ^ e ≤ (u + v) ^ y * v ^ (A ∸ y)) (NP.m∸[m∸n]≡n m≤A)
      (tail-pointwise (A ∸ m) y A u v (NP.m≤n+o⇒m∸n≤o A m (NP.≤-trans (NP.m≤n+m∸n A y) (NP.≤-trans (NP.+-monoʳ-≤ y (NP.≤ᵇ⇒≤ _ m (subst Bool.T (sym eq) tt))) (NP.≤-reflexive (NP.+-comm y m))))) y≤A))
