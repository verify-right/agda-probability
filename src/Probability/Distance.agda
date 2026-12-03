{-# OPTIONS --safe --without-K #-}
-- Statistical distance of rational weight vectors,
--   SD(w, v) = ½ Σᵢ |wᵢ − vᵢ|,
-- its triangle inequality, the bound |Pr_w[A] − Pr_v[A]| ≤ SD(w, v) for
-- weights of equal total, data processing through stochastic kernels,
-- and the coupling inequality SD(w, v) ≤ Pr_C[i ≠ j] for any coupling C.
module Probability.Distance where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _≤_; ∣_∣; nonNegative)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Rational
open import Matrix.Ring (CommutativeRing.ring QP.+-*-commutativeRing) using (sum-neg)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring QP.+-*-commutativeRing) using (∑-distrib-+)

private
  sum-sub : ∀ {n} (f g : Fin n → ℚ) → sum (λ i → f i ℚ.- g i) ≡ sum f ℚ.- sum g
  sum-sub {n} f g = trans (∑-distrib-+ {n} f (λ i → ℚ.- g i)) (cong (sum f ℚ.+_) (sum-neg {n} g))

  -- |Σ f| ≤ Σ |f|.
  abs-sum : ∀ {n} (f : Fin n → ℚ) → ∣ sum f ∣ ≤ sum (λ i → ∣ f i ∣)
  abs-sum {zero} f = QP.≤-refl
  abs-sum {suc n} f = QP.≤-trans (QP.∣p+q∣≤∣p∣+∣q∣ (f zero) (sum (λ i → f (suc i)))) (QP.+-mono-≤ (QP.≤-refl {∣ f zero ∣}) (abs-sum (λ i → f (suc i))))

  nonneg-product : ∀ {x k} → 0ℚ ≤ x → 0ℚ ≤ k → 0ℚ ≤ x ℚ.* k
  nonneg-product {x} {k} 0≤x 0≤k = QP.nonNegative⁻¹ _ {{QP.nonNeg*nonNeg⇒nonNeg x {{nonNegative 0≤x}} k {{nonNegative 0≤k}}}}

  neg-scale : ∀ d k → ℚ.- (d ℚ.* k) ≡ ℚ.- d ℚ.* k
  neg-scale = solve-∀

  -- |d·k| = |d|·k for k ≥ 0.
  abs-scale : ∀ d {k} → 0ℚ ≤ k → ∣ d ℚ.* k ∣ ≡ ∣ d ∣ ℚ.* k
  abs-scale d {k} 0≤k with QP.≤-total 0ℚ d
  ... | inj₁ 0≤d = trans (QP.0≤p⇒∣p∣≡p (nonneg-product 0≤d 0≤k)) (cong (ℚ._* k) (sym (QP.0≤p⇒∣p∣≡p 0≤d)))
  ... | inj₂ d≤0 = trans (sym (QP.∣-p∣≡∣p∣ (d ℚ.* k)))
      (trans (cong ∣_∣ (neg-scale d k))
        (trans (QP.0≤p⇒∣p∣≡p (nonneg-product 0≤-d 0≤k))
          (cong (ℚ._* k) (trans (sym (QP.0≤p⇒∣p∣≡p 0≤-d)) (QP.∣-p∣≡∣p∣ d)))))
    where
    0≤-d = QP.neg-antimono-≤ d≤0

  -- |a − b| ≤ a + b for a, b ≥ 0.
  abs-sub : ∀ {a b} → 0ℚ ≤ a → 0ℚ ≤ b → ∣ a ℚ.- b ∣ ≤ a ℚ.+ b
  abs-sub {a} {b} 0≤a 0≤b = subst₂ (λ x y → ∣ a ℚ.- b ∣ ≤ x ℚ.+ y) (QP.0≤p⇒∣p∣≡p 0≤a) (QP.0≤p⇒∣p∣≡p 0≤b) (QP.∣p-q∣≤∣p∣+∣q∣ a b)

  -- Σ wᵢfᵢ − Σ vᵢfᵢ = Σ (wᵢ − vᵢ)fᵢ.
  difference : ∀ {n} (w v f : Fin n → ℚ) → sum (λ i → w i ℚ.* f i) ℚ.- sum (λ i → v i ℚ.* f i) ≡ sum (λ i → (w i ℚ.- v i) ℚ.* f i)
  difference {n} w v f = trans (sym (sum-sub (λ i → w i ℚ.* f i) (λ i → v i ℚ.* f i))) (sum-cong-≋ {n} (λ i → l (w i) (v i) (f i)))
    where
    l : ∀ a b c → a ℚ.* c ℚ.- b ℚ.* c ≡ (a ℚ.- b) ℚ.* c
    l = solve-∀

  complement : ∀ b → indicator b ℚ.+ indicator (not b) ≡ 1ℚ
  complement true = refl
  complement false = refl

  -- x·[b] + x·[¬b] = x.
  split : ∀ x b → x ℚ.* indicator b ℚ.+ x ℚ.* indicator (not b) ≡ x
  split x b = trans (sym (QP.*-distribˡ-+ x _ _)) (trans (cong (x ℚ.*_) (complement b)) (QP.*-identityʳ x))

  2ℚ : ℚ
  2ℚ = 1ℚ ℚ.+ 1ℚ

  two-halves : ∀ x → 2ℚ ℚ.* (½ ℚ.* x) ≡ x
  two-halves = solve-∀

  double : ∀ x → 2ℚ ℚ.* x ≡ x ℚ.+ x
  double = solve-∀

  instance
    2-positive : ℚ.Positive 2ℚ
    2-positive = _

------------------------------------------------------------------------
-- Distance.

-- The ℓ¹ distance Σᵢ |wᵢ − vᵢ|; statistical distance is half of it.
distance : ∀ {n} → Weights n → Weights n → ℚ
distance w v = sum (λ i → ∣ w i ℚ.- v i ∣)

SD : ∀ {n} → Weights n → Weights n → ℚ
SD w v = ½ ℚ.* distance w v

distance-sym : ∀ {n} (w v : Weights n) → distance w v ≡ distance v w
distance-sym {n} w v = sum-cong-≋ {n} (λ i → trans (sym (QP.∣-p∣≡∣p∣ _)) (cong ∣_∣ (flip (w i) (v i))))
  where
  flip : ∀ a b → ℚ.- (a ℚ.- b) ≡ b ℚ.- a
  flip = solve-∀

distance-triangle : ∀ {n} (u v w : Weights n) → distance u w ≤ distance u v ℚ.+ distance v w
distance-triangle {n} u v w = QP.≤-trans
  (sum-mono (λ i → subst (_≤ ∣ u i ℚ.- v i ∣ ℚ.+ ∣ v i ℚ.- w i ∣) (cong ∣_∣ (join (u i) (v i) (w i))) (QP.∣p+q∣≤∣p∣+∣q∣ (u i ℚ.- v i) (v i ℚ.- w i))))
  (QP.≤-reflexive (∑-distrib-+ {n} _ _))
  where
  join : ∀ a b c → (a ℚ.- b) ℚ.+ (b ℚ.- c) ≡ a ℚ.- c
  join = solve-∀

SD-triangle : ∀ {n} (u v w : Weights n) → SD u w ≤ SD u v ℚ.+ SD v w
SD-triangle u v w = QP.≤-trans (QP.*-monoˡ-≤-nonNeg ½ (distance-triangle u v w))
  (QP.≤-reflexive (QP.*-distribˡ-+ ½ (distance u v) (distance v w)))

------------------------------------------------------------------------
-- Events.

-- For weights of equal total, |Pr_w[A] − Pr_v[A]| ≤ SD(w, v).
event-bound : ∀ {n} (w v : Weights n) (A : Fin n → Bool) → total w ≡ total v →
  ∣ Pr w A ℚ.- Pr v A ∣ ≤ SD w v
event-bound {n} w v A same = QP.*-cancelˡ-≤-pos 2ℚ (QP.≤-trans twice (QP.≤-reflexive (sym (two-halves (distance w v)))))
  where
  d : Fin n → ℚ
  d i = w i ℚ.- v i
  part : (Fin n → Bool) → ℚ
  part B = sum (λ i → d i ℚ.* indicator (B i))
  P = part A
  N = part (λ i → not (A i))
  P+N : P ℚ.+ N ≡ 0ℚ
  P+N = trans (sym (∑-distrib-+ {n} _ _))
    (trans (sum-cong-≋ {n} (λ i → trans (split (d i) (A i)) (sym (QP.*-identityʳ (d i)))))
      (trans (sym (difference w v (λ _ → 1ℚ))) (trans (cong (ℚ._- total v) same) (QP.+-inverseʳ (total v)))))
  N≡-P : N ≡ ℚ.- P
  N≡-P = trans (sym (r P N)) (trans (cong (λ x → ℚ.- P ℚ.+ x) P+N) (QP.+-identityʳ _))
    where
    r : ∀ p q → ℚ.- p ℚ.+ (p ℚ.+ q) ≡ q
    r = solve-∀
  bound : ∀ (B : Fin n → Bool) → ∣ part B ∣ ≤ sum (λ i → ∣ d i ∣ ℚ.* indicator (B i))
  bound B = QP.≤-trans (abs-sum {n} (λ i → d i ℚ.* indicator (B i))) (QP.≤-reflexive (sum-cong-≋ {n} (λ i → abs-scale (d i) (indicator-nonneg (B i)))))
  twice : 2ℚ ℚ.* ∣ Pr w A ℚ.- Pr v A ∣ ≤ distance w v
  twice = QP.≤-trans (QP.≤-reflexive (trans (cong (λ x → 2ℚ ℚ.* ∣ x ∣) (difference w v _))
      (trans (double ∣ P ∣) (cong (∣ P ∣ ℚ.+_) (trans (sym (QP.∣-p∣≡∣p∣ P)) (cong ∣_∣ (sym N≡-P)))))))
    (QP.≤-trans (QP.+-mono-≤ (bound A) (bound (λ i → not (A i))))
      (QP.≤-reflexive (trans (sym (∑-distrib-+ {n} _ _)) (sum-cong-≋ {n} (λ i → split ∣ d i ∣ (A i))))))

------------------------------------------------------------------------
-- Data processing.

-- A stochastic kernel does not increase distance.
data-processing : ∀ {n m} (w v : Weights n) (K : Matrix n m) → Stochastic K →
  distance (w >>= K) (v >>= K) ≤ distance w v
data-processing {n} {m} w v K s = QP.≤-trans
  (QP.≤-reflexive (sum-cong-≋ {m} (λ j → cong ∣_∣ (difference w v (λ i → K i j)))))
  (QP.≤-trans (sum-mono (λ j → QP.≤-trans (abs-sum {n} (λ i → d i ℚ.* K i j)) (QP.≤-reflexive (sum-cong-≋ {n} (λ i → abs-scale (d i) (proj₁ (s i) j))))))
    (QP.≤-reflexive (trans (∑-comm {m} {n} (λ j i → ∣ d i ∣ ℚ.* K i j))
      (sum-cong-≋ {n} (λ i → trans (sym (*-distribˡ-sum {m} ∣ d i ∣ (K i)))
        (trans (cong (∣ d i ∣ ℚ.*_) (row-total i)) (QP.*-identityʳ _)))))))
  where
  d : Fin n → ℚ
  d i = w i ℚ.- v i
  row-total : ∀ i → sum (K i) ≡ 1ℚ
  row-total i = trans (sum-cong-≋ {m} (λ j → sym (QP.*-identityʳ (K i j)))) (proj₂ (s i))

SD-data-processing : ∀ {n m} (w v : Weights n) (K : Matrix n m) → Stochastic K → SD (w >>= K) (v >>= K) ≤ SD w v
SD-data-processing w v K s = QP.*-monoˡ-≤-nonNeg ½ (data-processing w v K s)

------------------------------------------------------------------------
-- Composition under bind.

-- Same first step: the distance is at most the expected distance of the
-- second steps. Only w ≥ 0 is needed.
bind-right : ∀ {n m} (w : Weights n) (K L : Matrix n m) → Nonneg w →
  distance (w >>= K) (w >>= L) ≤ E w (λ i → distance (K i) (L i))
bind-right {n} {m} w K L nn = QP.≤-trans
  (sum-mono (λ j → QP.≤-trans (QP.≤-reflexive (cong ∣_∣ (pull j))) (QP.≤-trans (abs-sum {n} (λ i → d i j ℚ.* w i))
    (QP.≤-reflexive (sum-cong-≋ {n} (λ i → abs-scale (d i j) (nn i)))))))
  (QP.≤-reflexive (trans (∑-comm {m} {n} (λ j i → ∣ d i j ∣ ℚ.* w i))
    (sum-cong-≋ {n} (λ i → trans (sym (*-distribʳ-sum {m} (w i) (λ j → ∣ d i j ∣))) (QP.*-comm _ (w i))))))
  where
  d : Fin n → Fin m → ℚ
  d i j = K i j ℚ.- L i j
  pull : ∀ j → (w >>= K) j ℚ.- (w >>= L) j ≡ sum (λ i → d i j ℚ.* w i)
  pull j = trans (cong₂ ℚ._-_ (sum-cong-≋ {n} (λ i → QP.*-comm (w i) (K i j))) (sum-cong-≋ {n} (λ i → QP.*-comm (w i) (L i j))))
    (difference (λ i → K i j) (λ i → L i j) w)

SD-bind-right : ∀ {n m} (w : Weights n) (K L : Matrix n m) → Nonneg w →
  SD (w >>= K) (w >>= L) ≤ E w (λ i → SD (K i) (L i))
SD-bind-right w K L nn = QP.≤-trans (QP.*-monoˡ-≤-nonNeg ½ (bind-right w K L nn))
  (QP.≤-reflexive (sym (E-scale w ½ (λ i → distance (K i) (L i)))))

-- Hybrid argument: SD(wK, vL) ≤ SD(w, v) + E_w[SD(Kᵢ, Lᵢ)]. The
-- expectation is over the first experiment; L must be stochastic.
SD-bind-bind : ∀ {n m} (w v : Weights n) (K L : Matrix n m) → Nonneg w → Stochastic L →
  SD (w >>= K) (v >>= L) ≤ SD w v ℚ.+ E w (λ i → SD (K i) (L i))
SD-bind-bind w v K L nn s = QP.≤-trans (SD-triangle (w >>= K) (w >>= L) (v >>= L))
  (QP.≤-trans (QP.+-mono-≤ (SD-bind-right w K L nn) (SD-data-processing w v L s))
    (QP.≤-reflexive (QP.+-comm (E w (λ i → SD (K i) (L i))) (SD w v))))

-- Uniform version: if every SD(Kᵢ, Lᵢ) ≤ ε and w is a distribution, then
-- SD(wK, vL) ≤ SD(w, v) + ε.
SD-bind-bind-uniform : ∀ {n m} (d : Distribution n) (v : Weights n) (K L : Matrix n m) → Stochastic L →
  ∀ ε → (∀ i → SD (K i) (L i) ≤ ε) → SD (weights d >>= K) (v >>= L) ≤ SD (weights d) v ℚ.+ ε
SD-bind-bind-uniform {n} d v K L s ε close = QP.≤-trans hybrid
  (QP.+-mono-≤ (QP.≤-refl {SD (weights d) v}) (QP.≤-trans (E-mono {n} {weights d} {λ i → SD (K i) (L i)} {λ _ → ε} (nonneg d) close)
    (QP.≤-reflexive (trans (E-commute ε) (trans (cong (ε ℚ.*_) (normalized d)) (QP.*-identityʳ ε))))))
  where
  hybrid : SD (weights d >>= K) (v >>= L) ≤ SD (weights d) v ℚ.+ E (weights d) (λ i → SD (K i) (L i))
  hybrid = SD-bind-bind (weights d) v K L (nonneg d) s
  E-commute : ∀ ε → E (weights d) (λ _ → ε) ≡ ε ℚ.* total (weights d)
  E-commute ε = trans (sum-cong-≋ {n} (λ i → trans (QP.*-comm (weights d i) ε) (cong (ε ℚ.*_) (sym (QP.*-identityʳ _))))) (sym (*-distribˡ-sum {n} ε (λ i → weights d i ℚ.* 1ℚ)))

------------------------------------------------------------------------
-- Couplings.

-- [i ≠ j].
differ : ∀ {n} → Fin n → Fin n → ℚ
differ i j = indicator (not (does (i ≟ j)))

-- A nonnegative joint weight with marginals w and v.
record Coupling {n} (w v : Weights n) : Set where
  field
    joint : Matrix n n
    joint-nonneg : ∀ i j → 0ℚ ≤ joint i j
    first-marginal : ∀ i → first joint i ≡ w i
    second-marginal : ∀ j → second joint j ≡ v j
open Coupling public

private
  I-decide : ∀ {n} (i j : Fin n) → I i j ≡ indicator (does (i ≟ j))
  I-decide zero zero = refl
  I-decide zero (suc j) = refl
  I-decide (suc i) zero = refl
  I-decide (suc i) (suc j) with i ≟ j | I-decide i j
  ... | yes _ | e = e
  ... | no _ | e = e

  -- Σⱼ f(j) = f(i) + Σⱼ f(j)[i ≠ j].
  diagonal-split : ∀ {n} (i : Fin n) (f : Fin n → ℚ) (eq : Fin n → Bool) → (∀ j → eq j ≡ does (i ≟ j)) →
    sum f ≡ f i ℚ.+ sum (λ j → f j ℚ.* indicator (not (eq j)))
  diagonal-split {n} i f eq h = trans (sum-cong-≋ {n} (λ j → sym (split (f j) (eq j))))
    (trans (∑-distrib-+ {n} _ _) (cong (ℚ._+ sum (λ j → f j ℚ.* indicator (not (eq j)))) (trans (sum-cong-≋ {n} (λ j → cong (λ b → f j ℚ.* indicator b) (h j)))
      (trans (sum-cong-≋ {n} (λ j → cong (f j ℚ.*_) (sym (I-decide i j)))) (trans (sum-cong-≋ {n} (λ j → QP.*-comm (f j) (I i j))) (delta-left i f))))))

  ≟-sym : ∀ {n} (i j : Fin n) → does (j ≟ i) ≡ does (i ≟ j)
  ≟-sym i j with i ≟ j | j ≟ i
  ... | yes refl | yes _ = refl
  ... | yes refl | no ne = ⊥-elim (ne refl)
  ... | no ne | yes refl = ⊥-elim (ne refl)
  ... | no _ | no _ = refl

-- SD(w, v) ≤ Pr_C[i ≠ j].
coupling-bound : ∀ {n} {w v : Weights n} (C : Coupling w v) → SD w v ≤ E₂ (joint C) differ
coupling-bound {n} {w} {v} C = QP.*-cancelˡ-≤-pos 2ℚ
  (QP.≤-trans (QP.≤-reflexive (two-halves (distance w v)))
    (QP.≤-trans (sum-mono pointwise)
      (QP.≤-reflexive (trans (∑-distrib-+ {n} _ _)
        (trans (cong (P ℚ.+_) (∑-comm {n} {n} (λ i j → c j i ℚ.* differ j i))) (sym (double P)))))))
  where
  c = joint C
  P = E₂ c differ
  row-off col-off : Fin n → ℚ
  row-off i = sum (λ j → c i j ℚ.* differ i j)
  col-off i = sum (λ j → c j i ℚ.* differ j i)
  cancel : ∀ x p q → (x ℚ.+ p) ℚ.- (x ℚ.+ q) ≡ p ℚ.- q
  cancel = solve-∀
  row-split : ∀ i → w i ≡ c i i ℚ.+ row-off i
  row-split i = trans (sym (first-marginal C i)) (diagonal-split i (c i) (λ j → does (i ≟ j)) (λ j → refl))
  col-split : ∀ i → v i ≡ c i i ℚ.+ col-off i
  col-split i = trans (sym (second-marginal C i)) (diagonal-split i (λ j → c j i) (λ j → does (j ≟ i)) (≟-sym i))
  pointwise : ∀ i → ∣ w i ℚ.- v i ∣ ≤ row-off i ℚ.+ col-off i
  pointwise i = subst (_≤ row-off i ℚ.+ col-off i)
    (cong ∣_∣ (trans (sym (cancel (c i i) (row-off i) (col-off i))) (sym (cong₂ ℚ._-_ (row-split i) (col-split i)))))
    (abs-sub (E-nonneg {w = c i} (joint-nonneg C i) (λ j → indicator-nonneg (not (does (i ≟ j)))))
             (E-nonneg {w = λ j → c j i} (λ j → joint-nonneg C j i) (λ j → indicator-nonneg (not (does (j ≟ i))))))
