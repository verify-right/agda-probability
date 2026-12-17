{-# OPTIONS --safe --without-K #-}
-- A distribution invariant under a transitive family of maps is uniform.
--
-- Let d be a distribution on Fin (n+1) and act : G → Fin (n+1) → Fin (n+1) a family of maps (for example a group
-- action) with weights d (act g x) = weights d x for all g, x. If the family is transitive (any x is sent to any y by
-- some g), then every weight equals 1/(n+1) (`transitive-uniform`). No group laws are used: invariance makes the
-- weights constant, and normalization fixes the constant.
-- Used for uniform sampling by conjugation (atg_11 §6: square-zero operators of fixed rank form one orbit).
module Probability.TransitiveUniform where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ; 1/_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.Rational

transitive-uniform : ∀ {n} (d : Distribution (suc n)) {G : Set} (act : G → Fin (suc n) → Fin (suc n)) →
  (∀ g x → weights d (act g x) ≡ weights d x) → (∀ x y → Σ G (λ g → act g x ≡ y)) →
  ∀ x → weights d x ≡ weights (uniform n) x
transitive-uniform {n} d act inv trans′ x =
  trans (sym (QP.*-identityʳ c))
  (trans (cong (c ℚ.*_) (sym (QP.*-inverseʳ (ofℕ (suc n)) {{nz}})))
  (trans (sym (QP.*-assoc c (ofℕ (suc n)) u))
  (trans (cong (ℚ._* u) total-c) (QP.*-identityˡ u))))
  where
  instance pos = ofℕ-suc-positive n
  nz = QP.pos⇒nonZero (ofℕ (suc n))
  u = 1/_ (ofℕ (suc n)) {{nz}}
  c = weights d x
  -- All weights equal c.
  const : ∀ y → weights d y ≡ c
  const y = let (g , e) = trans′ x y in trans (cong (weights d) (sym e)) (inv g x)
  -- Normalization: c · (n + 1) = 1.
  total-c : c ℚ.* ofℕ (suc n) ≡ 1ℚ
  total-c = trans (sym (trans (E-cong {suc n} {weights d} {λ _ → c} {λ _ → 1ℚ} {λ _ → 1ℚ} const (λ _ → refl))
    (trans (E-constant {suc n} c (λ _ → 1ℚ))
      (trans (cong (c ℚ.*_) (trans (sum-cong-≋ {suc n} (λ _ → QP.*-identityˡ 1ℚ)) (sum-indicator {suc n} (λ _ → true))))
        (cong (λ k → c ℚ.* ofℕ k) (count-all (suc n)))))))
    (normalized d)
