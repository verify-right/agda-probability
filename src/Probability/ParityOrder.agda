{-# OPTIONS --safe --without-K #-}
-- For normalized rational laws, increasing parity bias decreases the
-- probability of the corresponding Boolean event.
module Probability.ParityOrder where

open import Data.Fin.Base using (Fin)
import Data.Nat.Base
import Data.Rational.Base
import Probability.Rational as R
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Bool.Base using (Bool)
open import Data.Rational.Base using (_<_; _≤_; 1ℚ) renaming (_+_ to _+ℚ_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; trans; subst₂)
open import Data.Empty using (⊥-elim)
import Probability.Parity Q.+-*-commutativeRing as Sign
open import Probability.Rational using (Distribution; weights; normalized; E; Pr)

bias-increase→probability-decrease : ∀ {n m} (d : Distribution n) (e : Distribution m)
  (X : Fin n → Bool) (Y : Fin m → Bool) →
  E (weights d) (λ i → Sign.sign (X i)) < E (weights e) (λ i → Sign.sign (Y i)) →
  Pr (weights e) Y < Pr (weights d) X
bias-increase→probability-decrease d e X Y increased with Pr (weights e) Y Q.<? Pr (weights d) X
... | yes smaller = smaller
... | no absent = ⊥-elim (Q.<-irrefl refl (subst₂ _<_ left right impossible))
  where
  ordered : Pr (weights d) X ≤ Pr (weights e) Y
  ordered = Q.≮⇒≥ absent
  impossible = Q.+-mono-<-≤ increased (Q.+-mono-≤ ordered ordered)
  left = trans (Sign.bias (weights d) X) (normalized d)
  right = trans (Sign.bias (weights e) Y) (normalized e)

-- If positive finite denominators normalize two bias numerators, a strict
-- cross-multiplied bias increase makes the associated probability smaller.
cross-bias→probability : ∀ (a b d e : Data.Nat.Base.ℕ) (p q : Data.Rational.Base.ℚ) →
  Data.Nat.Base._<_ (a Data.Nat.Base.* e) (b Data.Nat.Base.* d) →
  R.ofℕ a Data.Rational.Base.+ (R.ofℕ 2 Data.Rational.Base.* p) Data.Rational.Base.* R.ofℕ d ≡ R.ofℕ d →
  R.ofℕ b Data.Rational.Base.+ (R.ofℕ 2 Data.Rational.Base.* q) Data.Rational.Base.* R.ofℕ e ≡ R.ofℕ e →
  q < p
cross-bias→probability a b d e p q cross first second with q Q.<? p
... | yes smaller = smaller
... | no absent = ⊥-elim (Q.<-irrefl refl (subst₂ _<_ left-eq right-eq contradiction))
  where
  import Data.Rational.Base as QBase
  import Data.Rational.Tactic.RingSolver as Solver
  open import Data.Rational.Base using (nonNegative)
  open import Relation.Binary.PropositionalEquality using (_≡_; cong; sym)
  import Probability.Rational as R
  open import Probability.HypergeometricInverse using (ofℕ-mul)
  ordered : p ≤ q
  ordered = Q.≮⇒≥ absent
  term-order : ((R.ofℕ 2 QBase.* p) QBase.* R.ofℕ d) QBase.* R.ofℕ e ≤
               ((R.ofℕ 2 QBase.* q) QBase.* R.ofℕ d) QBase.* R.ofℕ e
  term-order = Q.*-monoʳ-≤-nonNeg (R.ofℕ e) {{nonNegative (R.ofℕ-nonneg e)}}
    (Q.*-monoʳ-≤-nonNeg (R.ofℕ d) {{nonNegative (R.ofℕ-nonneg d)}}
      (Q.*-monoˡ-≤-nonNeg (R.ofℕ 2) {{nonNegative (R.ofℕ-nonneg 2)}} ordered))
  cross-rational : R.ofℕ a QBase.* R.ofℕ e < R.ofℕ b QBase.* R.ofℕ d
  cross-rational = subst₂ _<_ (ofℕ-mul a e) (ofℕ-mul b d) (R.ofℕ-strict cross)
  contradiction = Q.+-mono-<-≤ cross-rational term-order
  lhs-reorder : ∀ a two p d e → a QBase.* e QBase.+ ((two QBase.* p) QBase.* d) QBase.* e ≡
    (a QBase.+ (two QBase.* p) QBase.* d) QBase.* e
  lhs-reorder = Solver.solve-∀
  rhs-reorder : ∀ b two q d e → b QBase.* d QBase.+ ((two QBase.* q) QBase.* d) QBase.* e ≡
    (b QBase.+ (two QBase.* q) QBase.* e) QBase.* d
  rhs-reorder = Solver.solve-∀
  left-eq = trans (lhs-reorder (R.ofℕ a) (R.ofℕ 2) p (R.ofℕ d) (R.ofℕ e)) (cong (QBase._* R.ofℕ e) first)
  right-eq = trans (rhs-reorder (R.ofℕ b) (R.ofℕ 2) q (R.ofℕ d) (R.ofℕ e))
    (trans (cong (QBase._* R.ofℕ d) second) (Q.*-comm (R.ofℕ e) (R.ofℕ d)))
