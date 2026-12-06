{-# OPTIONS --safe --without-K #-}
-- Theorem 5 of ePrint 2026/461 (moving weight from r₁, r₂ to e), with a
-- proof that accounts for the dependence ignored in the paper.
--
-- With w_x = w_y = A, w_r1 = w_r2 = B and w_e = W, the coordinate
-- probability of e′ = x·r₂ + r₁·y + e is P = (1 − b_B² (1 − 2W/n))/2,
-- b_B = D_B / C(n, B), D_B = `bias-num` n A B (`ParityBias`, piling-up).
-- One step δ → δ + 1 replaces (B, W) by (B − 1, W + 2), and P decreases
-- iff D_B²(n − 2W)·C(n, B−1)² < D_{B−1}²(n − 2W − 4)·C(n, B)².
--
-- `decay`: B·D_B + (n − B + 2)·D_{B−2} = (n − 2A)·D_{B−1} (three-term
-- recurrence, `Krawtchouk.three-term`), so B·D_B ≤ (n − 2A)·D_{B−1}: each
-- extra element of r multiplies the bias by at most (n − 2A)/(n − B + 1),
-- with the B·C(n, B) = (n − B + 1)·C(n, B − 1) normalisation.
-- `step`: if 1 ≤ A, 2AB < n, 2(W + 2) < n and
--   (n − 2A)²·(n − 2W) < (n − B + 1)²·(n − 2W − 4)            (H)
-- then P(δ + 1) < P(δ). (H) needs roughly 2A > B + 1; the paper's
-- hypotheses w_x ≥ 66, n > w_x² do not imply it, and (H) is what the
-- proof uses. `hqc-128`, `hqc-192`, `hqc-256` check (H) and the other
-- hypotheses for every step δ < w_r − w_x of the HQC parameter sets.
module Probability.Redistribution where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Base
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
import Data.Integer.Tactic.RingSolver as ZS
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Probability.FixedWeight using (choose)
open import Probability.ParityMonotone using (odd-terms; absorption; absorb; positive)
open import Probability.ParityBias using (bias-num; bias-positive)
open import Probability.Krawtchouk using (K; three-term; K-bias)

private
  cast-∸ : ∀ n b → b ≤ n → + (n ∸ b) ≡ + n ℤ.- + b
  cast-∸ n b b≤n = trans (sym (id (+ b) (+ (n ∸ b)))) (cong (λ t → t ℤ.- + b) (trans (sym (ZP.pos-+ b (n ∸ b))) (cong +_ (NP.m+[n∸m]≡n b≤n))))
    where
    id : ∀ x d → x ℤ.+ d ℤ.- x ≡ d
    id = ZS.solve-∀

  below : ∀ n A B i → 1 ≤ A → A ≤ n → 2 * (A * B) < n → i ≤ B → 2 * odd-terms n A i < choose n i
  below n A B i 1≤A A≤n lt i≤B = bias-positive n A i 1≤A A≤n (NP.≤-<-trans (NP.*-monoʳ-≤ 2 (NP.*-monoʳ-≤ A i≤B)) lt)

  injective-sum : ∀ x y z → + x ℤ.+ + y ≡ + z → x + y ≡ z
  injective-sum x y z e = ZP.+-injective (trans (ZP.pos-+ x y) e)

-- B·D_B + (n − B + 2)·D_{B−2} = (n − 2A)·D_{B−1}, B = b + 2, n = A + m.
decay : ∀ A m b → 1 ≤ A → 2 * (A * suc (suc b)) < A + m →
  suc (suc b) * bias-num (A + m) A (suc (suc b)) + (A + m ∸ b) * bias-num (A + m) A b ≡ (m ∸ A) * bias-num (A + m) A (suc b)
decay A m b 1≤A lt = injective-sum (suc (suc b) * bias-num (A + m) A (suc (suc b))) ((A + m ∸ b) * bias-num (A + m) A b) ((m ∸ A) * bias-num (A + m) A (suc b))
  (trans (cong₂ ℤ._+_ (ZP.pos-* (suc (suc b)) D₂) (ZP.pos-* (n ∸ b) D₀))
    (trans (cong₂ (λ p q → p ℤ.+ q) (cong (ℤ._*_ (+ suc (suc b))) (sym k₂)) (cong₂ ℤ._*_ (trans (cast-∸ n b b≤n) (cong (ℤ._- + b) (ZP.pos-+ A m))) (sym k₀)))
      (trans (lin (+ suc (suc b)) (+ b) (K A m (suc (suc b))) (K A m b) (K A m (suc b)) (+ m) (+ A) (three-term A m b))
        (trans (cong₂ ℤ._*_ (sym (cast-∸ m A A≤m)) k₁) (sym (ZP.pos-* (m ∸ A) D₁))))))
  where
  n = A + m
  D₀ = bias-num n A b
  D₁ = bias-num n A (suc b)
  D₂ = bias-num n A (suc (suc b))
  2A≤2AB : 2 * A ≤ 2 * (A * suc (suc b))
  2A≤2AB = NP.*-monoʳ-≤ 2 (NP.m≤m*n A (suc (suc b)))
  A≤n : A ≤ n
  A≤n = NP.m≤m+n A m
  A≤m : A ≤ m
  A≤m = NP.+-cancelˡ-≤ A A m (NP.≤-trans (NP.≤-reflexive (re A)) (NP.<⇒≤ (NP.≤-<-trans 2A≤2AB lt)))
    where
    re : ∀ A → A + A ≡ 2 * A
    re = solve-∀
  b≤n : b ≤ n
  b≤n = NP.≤-trans (NP.n≤1+n b) (NP.≤-trans (NP.n≤1+n (suc b)) (NP.≤-trans (NP.m≤n*m (suc (suc b)) (2 * A) {{Data.Nat.Base.>-nonZero (NP.*-monoʳ-< 2 1≤A)}})
          (NP.≤-trans (NP.≤-reflexive (re A b)) (NP.<⇒≤ lt))))
    where
    re : ∀ A b → 2 * A * suc (suc b) ≡ 2 * (A * suc (suc b))
    re = solve-∀
  k : ∀ i → i ≤ suc (suc b) → K A m i ≡ + bias-num n A i
  k i i≤ = K-bias A m i (NP.<⇒≤ (below n A (suc (suc b)) i 1≤A A≤n lt i≤))
  k₀ = k b (NP.≤-trans (NP.n≤1+n b) (NP.n≤1+n (suc b)))
  k₁ = k (suc b) (NP.n≤1+n (suc b))
  k₂ = k (suc (suc b)) NP.≤-refl
  lin : ∀ β₂ β k₂ k₀ k₁ M a → β₂ ℤ.* k₂ ℤ.- β ℤ.* k₀ ≡ (M ℤ.- a) ℤ.* k₁ ℤ.- (M ℤ.+ a) ℤ.* k₀ →
    β₂ ℤ.* k₂ ℤ.+ ((a ℤ.+ M) ℤ.- β) ℤ.* k₀ ≡ (M ℤ.- a) ℤ.* k₁
  lin β₂ β k₂ k₀ k₁ M a e = trans (id₁ β₂ β k₂ k₀ M a) (trans (cong (λ t → t ℤ.+ (a ℤ.+ M) ℤ.* k₀) e) (id₂ k₁ k₀ M a))
    where
    id₁ : ∀ β₂ β k₂ k₀ M a → β₂ ℤ.* k₂ ℤ.+ ((a ℤ.+ M) ℤ.- β) ℤ.* k₀ ≡ (β₂ ℤ.* k₂ ℤ.- β ℤ.* k₀) ℤ.+ (a ℤ.+ M) ℤ.* k₀
    id₁ = ZS.solve-∀
    id₂ : ∀ k₁ k₀ M a → ((M ℤ.- a) ℤ.* k₁ ℤ.- (M ℤ.+ a) ℤ.* k₀) ℤ.+ (a ℤ.+ M) ℤ.* k₀ ≡ (M ℤ.- a) ℤ.* k₁
    id₂ = ZS.solve-∀

-- B·C(n, B) = (n − B + 1)·C(n, B − 1), B = b + 2, n = b + 2 + j.
normalise : ∀ b j → suc (suc b) * choose (suc (suc b + j)) (suc (suc b)) ≡ suc j * choose (suc (suc b + j)) (suc b)
normalise b j = trans (absorption (suc b + j) (suc b)) (sym (absorb (suc b) j))

-- One step δ → δ + 1 of Theorem 5: (B, W) ↦ (B − 1, W + 2) lowers P.
step : ∀ A m b W → 1 ≤ A → 2 * (A * suc (suc b)) < A + m → 2 * (W + 2) ≤ A + m →
  let n = A + m in
  (m ∸ A) * (m ∸ A) * (n ∸ 2 * W) < (n ∸ suc b) * (n ∸ suc b) * (n ∸ 2 * (W + 2)) →
  bias-num n A (suc (suc b)) * bias-num n A (suc (suc b)) * (n ∸ 2 * W) * (choose n (suc b) * choose n (suc b))
    < bias-num n A (suc b) * bias-num n A (suc b) * (n ∸ 2 * (W + 2)) * (choose n (suc (suc b)) * choose n (suc (suc b)))
step A m b W 1≤A lt lW H = NP.*-cancelˡ-< (β * β) _ _ (NP.≤-<-trans (NP.≤-trans (NP.≤-reflexive s₁) s₂) (subst₂ _<_ (sym s₃) s₅ s₄))
  where
  n = A + m
  β = suc (suc b)
  D₂ = bias-num n A β
  D₁ = bias-num n A (suc b)
  C₁ = choose n (suc b)
  C₂ = choose n β
  W₀ = n ∸ 2 * W
  W′ = n ∸ 2 * (W + 2)
  N′ = n ∸ suc b
  a = m ∸ A
  βD : β * D₂ ≤ a * D₁
  βD = subst (β * D₂ ≤_) (decay A m b 1≤A lt) (NP.m≤m+n (β * D₂) _)
  β≤n : β ≤ n
  β≤n = NP.≤-trans (NP.m≤n*m β (2 * A) {{Data.Nat.Base.>-nonZero (NP.*-monoʳ-< 2 1≤A)}}) (NP.≤-trans (NP.≤-reflexive (re A b)) (NP.<⇒≤ lt))
    where
    re : ∀ A b → 2 * A * suc (suc b) ≡ 2 * (A * suc (suc b))
    re = solve-∀
  βC : β * C₂ ≡ N′ * C₁
  βC with NP.m≤n⇒∃[o]m+o≡n β≤n
  ... | j , e = subst (λ t → β * choose t β ≡ (t ∸ suc b) * choose t (suc b)) e
                  (trans (normalise b j) (cong (λ t → t * choose (suc (suc b + j)) (suc b)) (sym (trans (cong (_∸ suc b) (sym (NP.+-suc (suc b) j))) (NP.m+n∸m≡n (suc b) (suc j))))))
  A≤n : A ≤ n
  A≤n = NP.m≤m+n A m
  D₁>0 : 0 < D₁
  D₁>0 = NP.m<n⇒0<n∸m (below n A β (suc b) 1≤A A≤n lt (NP.n≤1+n (suc b)))
  C₁>0 : 0 < C₁
  C₁>0 with NP.m≤n⇒∃[o]m+o≡n (NP.≤-trans (NP.n≤1+n (suc b)) β≤n)
  ... | o , e = subst (λ t → 0 < choose t (suc b)) e (positive (suc b) o)
  X = W₀ * (C₁ * C₁)
  s₁ : β * β * (D₂ * D₂ * W₀ * (C₁ * C₁)) ≡ (β * D₂) * (β * D₂) * X
  s₁ = re β D₂ W₀ C₁
    where
    re : ∀ β d w c → β * β * (d * d * w * (c * c)) ≡ (β * d) * (β * d) * (w * (c * c))
    re = solve-∀
  s₂ : (β * D₂) * (β * D₂) * X ≤ (a * D₁) * (a * D₁) * X
  s₂ = NP.*-monoˡ-≤ X (NP.*-mono-≤ βD βD)
  s₃ : (a * D₁) * (a * D₁) * X ≡ (D₁ * C₁) * (D₁ * C₁) * (a * a * W₀)
  s₃ = re a D₁ W₀ C₁
    where
    re : ∀ a d w c → (a * d) * (a * d) * (w * (c * c)) ≡ (d * c) * (d * c) * (a * a * w)
    re = solve-∀
  s₄ : (D₁ * C₁) * (D₁ * C₁) * (a * a * W₀) < (D₁ * C₁) * (D₁ * C₁) * (N′ * N′ * W′)
  s₄ = NP.*-monoʳ-< ((D₁ * C₁) * (D₁ * C₁)) {{Data.Nat.Base.>-nonZero (NP.*-mono-< (NP.*-mono-< D₁>0 C₁>0) (NP.*-mono-< D₁>0 C₁>0))}} H
  s₅ : (D₁ * C₁) * (D₁ * C₁) * (N′ * N′ * W′) ≡ β * β * (D₁ * D₁ * W′ * (C₂ * C₂))
  s₅ = trans (re D₁ C₁ N′ W′) (trans (cong (λ t → D₁ * D₁ * W′ * (t * t)) (sym βC)) (re′ D₁ W′ β C₂))
    where
    re : ∀ d c N w → (d * c) * (d * c) * (N * N * w) ≡ d * d * w * ((N * c) * (N * c))
    re = solve-∀
    re′ : ∀ d w β c → d * d * w * ((β * c) * (β * c)) ≡ β * β * (d * d * w * (c * c))
    re′ = solve-∀

------------------------------------------------------------------------
-- Every step δ = 0 … w_r − w_x − 1 at the HQC parameter sets.

open import Data.Bool.Base using (Bool; true; false; T; _∧_)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_×_)
open import Data.Sum.Base using (inj₁; inj₂)

-- The hypotheses of `step` at B = b + 2 = w_r − δ, W = w_r + 2δ.
conditions : ℕ → ℕ → ℕ → ℕ → Bool
conditions A m wr δ =
  let n = A + m ; b = wr ∸ δ ∸ 2 ; W = wr + 2 * δ in
  (2 * (A * suc (suc b)) Data.Nat.Base.<ᵇ n) ∧ (2 * (W + 2) Data.Nat.Base.≤ᵇ n)
  ∧ ((m ∸ A) * (m ∸ A) * (n ∸ 2 * W) Data.Nat.Base.<ᵇ (n ∸ suc b) * (n ∸ suc b) * (n ∸ 2 * (W + 2)))

every : (ℕ → Bool) → ℕ → Bool
every p zero = true
every p (suc k) = p k ∧ every p k

private
  ∧-split : ∀ {x y} → T (x ∧ y) → T x × T y
  ∧-split {true} {true} _ = tt , tt

  extract : ∀ p k → T (every p k) → ∀ d → d < k → T (p d)
  extract p (suc k) t d d<k with ∧-split {p k} t | NP.m≤n⇒m<n∨m≡n d<k
  ... | pk , rest | inj₁ (s≤s d<k′) = extract p k rest d d<k′
  ... | pk , rest | inj₂ refl = pk

-- Decode the computational certificate into the three mathematical guards.
conditions-sound : ∀ A m wr δ → T (conditions A m wr δ) →
  let n = A + m ; b = wr ∸ δ ∸ 2 ; W = wr + 2 * δ in
  (2 * (A * suc (suc b)) < n) ×
  (2 * (W + 2) ≤ n) ×
  ((m ∸ A) * (m ∸ A) * (n ∸ 2 * W) <
    (n ∸ suc b) * (n ∸ suc b) * (n ∸ 2 * (W + 2)))
conditions-sound A m wr δ t with ∧-split {(2 * (A * suc (suc (wr ∸ δ ∸ 2)))) Data.Nat.Base.<ᵇ (A + m)} t
... | c₁ , rest with ∧-split {(2 * (wr + 2 * δ + 2)) Data.Nat.Base.≤ᵇ (A + m)} rest
... | c₂ , c₃ = NP.<ᵇ⇒< _ _ c₁ , NP.≤ᵇ⇒≤ _ _ c₂ , NP.<ᵇ⇒< _ _ c₃

-- `step` from the Boolean conditions.
step-checked : ∀ A m wr δ → 1 ≤ A → T (conditions A m wr δ) →
  let n = A + m ; b = wr ∸ δ ∸ 2 ; W = wr + 2 * δ in
  bias-num n A (suc (suc b)) * bias-num n A (suc (suc b)) * (n ∸ 2 * W) * (choose n (suc b) * choose n (suc b))
    < bias-num n A (suc b) * bias-num n A (suc b) * (n ∸ 2 * (W + 2)) * (choose n (suc (suc b)) * choose n (suc (suc b)))
step-checked A m wr δ 1≤A t with conditions-sound A m wr δ t
... | c₁ , c₂ , c₃ = step A m (wr ∸ δ ∸ 2) (wr + 2 * δ) 1≤A c₁ c₂ c₃

-- HQC-128 (n = 17669, w_x = w_y = 66, w_r = 75), HQC-192 (35851, 100, 114),
-- HQC-256 (57637, 131, 149): every step δ → δ + 1 with δ < w_r − w_x
-- strictly lowers P.
hqc-128 : ∀ δ → δ < 9 → T (conditions 66 17603 75 δ)
hqc-128 = extract (conditions 66 17603 75) 9 tt

hqc-192 : ∀ δ → δ < 14 → T (conditions 100 35751 114 δ)
hqc-192 = extract (conditions 100 35751 114) 14 tt

hqc-256 : ∀ δ → δ < 18 → T (conditions 131 57506 149 δ)
hqc-256 = extract (conditions 131 57506 149) 18 tt
