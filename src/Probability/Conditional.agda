{-# OPTIONS --safe --without-K #-}
-- Conditional probability and conditional expectation over a finite
-- partition, for rational weights. Conditioning on B requires an explicit
-- proof that Pr[B] ≠ 0 (an instance argument).
module Probability.Conditional where

open import Data.Fin.Base using (Fin)
import Data.Nat.Base
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; _∧_)
import Data.Bool.Properties as BP
open import Data.Rational.Base as ℚ using (ℚ; NonZero; 1/_; 0ℚ)
import Data.Rational.Properties as QP
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.Rational
open import Probability.Joint semiring

-- The block {i : part i = k} of a partition.
block : ∀ {n K} → (Fin n → Fin K) → Fin K → Fin n → Bool
block part k i = does (part i ≟ k)

------------------------------------------------------------------------
-- Conditional probability.

-- Pr[A | B] = Pr[A ∧ B] / Pr[B].
given : ∀ {n} (w : Weights n) (A B : Fin n → Bool) → .{{NonZero (Pr w B)}} → ℚ
given w A B = Pr w (λ i → A i ∧ B i) ℚ.* 1/ Pr w B

-- Pr[A | B]·Pr[B] = Pr[A ∧ B].
given-mul : ∀ {n} (w : Weights n) A B .{{_ : NonZero (Pr w B)}} → given w A B ℚ.* Pr w B ≡ Pr w (λ i → A i ∧ B i)
given-mul w A B = trans (QP.*-assoc (Pr w (λ i → A i ∧ B i)) (1/ Pr w B) (Pr w B)) (trans (cong (Pr w (λ i → A i ∧ B i) ℚ.*_) (QP.*-inverseˡ (Pr w B))) (QP.*-identityʳ _))

-- Bayes: Pr[A | B]·Pr[B] = Pr[B | A]·Pr[A].
bayes : ∀ {n} (w : Weights n) A B .{{_ : NonZero (Pr w A)}} .{{_ : NonZero (Pr w B)}} →
  given w A B ℚ.* Pr w B ≡ given w B A ℚ.* Pr w A
bayes {n} w A B = trans (given-mul w A B) (trans (E-cong {n} {w} {w} (λ _ → refl) (λ i → cong indicator (BP.∧-comm (A i) (B i))))
  (sym (given-mul w B A)))

-- Law of total probability: Pr[A] = Σₖ Pr[A | Bₖ]·Pr[Bₖ] when every
-- block has nonzero mass.
total-probability-given : ∀ {n K} (w : Weights n) (A : Fin n → Bool) (part : Fin n → Fin K) →
  (nz : ∀ k → NonZero (Pr w (block part k))) →
  Pr w A ≡ sum (λ k → given w A (block part k) {{nz k}} ℚ.* Pr w (block part k))
total-probability-given {K = K} w A part nz = trans (total-probability w A part)
  (sum-cong-≋ {K} (λ k → sym (given-mul w A (block part k) {{nz k}})))

-- Two-sided domination σ·v ≤ w ≤ τ·v (σ, τ ≥ 0) transfers to conditional
-- probabilities: σ·Pr_w[A | B] ≤ τ·Pr_v[A | B]. So conditioning costs the
-- factor τ/σ, not τ.
given-dominated : ∀ {n} (w v : Weights n) (σ τ : ℚ) A B → Nonneg w → Nonneg v → 0ℚ ℚ.≤ σ → 0ℚ ℚ.≤ τ →
  (∀ i → σ ℚ.* v i ℚ.≤ w i) → (∀ i → w i ℚ.≤ τ ℚ.* v i) →
  .{{_ : NonZero (Pr w B)}} .{{_ : NonZero (Pr v B)}} →
  σ ℚ.* given w A B ℚ.≤ τ ℚ.* given v A B
given-dominated {n} w v σ τ A B nnw nnv σ≥0 τ≥0 low high =
  QP.*-cancelʳ-≤-pos (Pr w B) {{QP.nonNeg∧nonZero⇒pos (Pr w B) {{ℚ.nonNegative (Pr-nonneg w B nnw)}}}} (begin
    σ ℚ.* g ℚ.* b                ≡⟨ QP.*-assoc σ g b ⟩
    σ ℚ.* (g ℚ.* b)              ≡⟨ cong (σ ℚ.*_) (given-mul w A B) ⟩
    σ ℚ.* a                      ≤⟨ QP.*-monoˡ-≤-nonNeg σ {{ℚ.nonNegative σ≥0}} (dominated-Pr τ high (λ i → A i ∧ B i)) ⟩
    σ ℚ.* (τ ℚ.* a′)             ≡⟨ cong (λ x → σ ℚ.* (τ ℚ.* x)) (sym (given-mul v A B)) ⟩
    σ ℚ.* (τ ℚ.* (g′ ℚ.* b′))    ≡⟨ regroup σ τ g′ b′ ⟩
    τ ℚ.* g′ ℚ.* (σ ℚ.* b′)      ≤⟨ QP.*-monoˡ-≤-nonNeg (τ ℚ.* g′) {{ℚ.nonNegative (nonneg-* τ≥0 g′≥0)}} (dominating-Pr σ low B) ⟩
    τ ℚ.* g′ ℚ.* b               ∎)
  where
  open QP.≤-Reasoning
  Pr-nonneg : ∀ (w : Weights n) A → Nonneg w → 0ℚ ℚ.≤ Pr w A
  Pr-nonneg w A nn = E-nonneg nn (λ i → indicator-nonneg (A i))
  a = Pr w (λ i → A i ∧ B i)
  b = Pr w B
  a′ = Pr v (λ i → A i ∧ B i)
  b′ = Pr v B
  g = given w A B
  g′ = given v A B
  nonneg-* : ∀ {x y} → 0ℚ ℚ.≤ x → 0ℚ ℚ.≤ y → 0ℚ ℚ.≤ x ℚ.* y
  nonneg-* {x} {y} x≥0 y≥0 = QP.nonNegative⁻¹ (x ℚ.* y) {{QP.nonNeg*nonNeg⇒nonNeg x {{ℚ.nonNegative x≥0}} y {{ℚ.nonNegative y≥0}}}}
  g′≥0 : 0ℚ ℚ.≤ g′
  g′≥0 = QP.*-cancelʳ-≤-pos b′ {{QP.nonNeg∧nonZero⇒pos b′ {{ℚ.nonNegative (Pr-nonneg v B nnv)}}}}
    (subst₂ ℚ._≤_ (sym (QP.*-zeroˡ b′)) (sym (given-mul v A B)) (Pr-nonneg v (λ i → A i ∧ B i) nnv))
    where open import Relation.Binary.PropositionalEquality using (subst₂)
  regroup : ∀ x y z u → x ℚ.* (y ℚ.* (z ℚ.* u)) ≡ y ℚ.* z ℚ.* (x ℚ.* u)
  regroup x y z u = trans (cong (x ℚ.*_) (sym (QP.*-assoc y z u))) (trans (sym (QP.*-assoc x (y ℚ.* z) u))
    (trans (cong (ℚ._* u) (QP.*-comm x (y ℚ.* z))) (QP.*-assoc (y ℚ.* z) x u)))

------------------------------------------------------------------------
-- Conditional expectation over a finite partition.

-- E[f | Bₖ] = E[f·[Bₖ]] / Pr[Bₖ].
expect-given : ∀ {n K} (w : Weights n) (f : Fin n → ℚ) (part : Fin n → Fin K) k → .{{NonZero (Pr w (block part k))}} → ℚ
expect-given w f part k = E w (λ i → f i ℚ.* indicator (block part k i)) ℚ.* 1/ Pr w (block part k)

expect-given-mul : ∀ {n K} (w : Weights n) f (part : Fin n → Fin K) k .{{_ : NonZero (Pr w (block part k))}} →
  expect-given w f part k ℚ.* Pr w (block part k) ≡ E w (λ i → f i ℚ.* indicator (block part k i))
expect-given-mul w f part k = trans (QP.*-assoc (E w (λ i → f i ℚ.* indicator (block part k i))) (1/ Pr w (block part k)) (Pr w (block part k)))
  (trans (cong (E w (λ i → f i ℚ.* indicator (block part k i)) ℚ.*_) (QP.*-inverseˡ (Pr w (block part k)))) (QP.*-identityʳ _))

-- Tower property: E[f] = Σₖ E[f | Bₖ]·Pr[Bₖ].
tower : ∀ {n K} (w : Weights n) (f : Fin n → ℚ) (part : Fin n → Fin K) →
  (nz : ∀ k → NonZero (Pr w (block part k))) →
  E w f ≡ sum (λ k → expect-given w f part k {{nz k}} ℚ.* Pr w (block part k))
tower {K = K} w f part nz = trans (total-expectation w f part)
  (sum-cong-≋ {K} (λ k → sym (expect-given-mul w f part k {{nz k}})))

-- Conditioning a uniform finite law cancels the ambient sample-space size.
-- The nonzero assumption is exactly the one required by `given`.
uniform-given-count : ∀ n (A B : Fin (Data.Nat.Base.suc n) → Bool)
  .{{nz : NonZero (Pr (weights (uniform n)) B)}} →
  given (weights (uniform n)) A B ℚ.* ofℕ (count B) ≡
  ofℕ (count (λ i → A i ∧ B i))
uniform-given-count n A B {{nz}} = cancel (trans (rearrange u g b)
  (trans (cong (g ℚ.*_) (sym (uniform-Pr n B)))
    (trans (given-mul (weights (uniform n)) A B {{nz}}) (uniform-Pr n (λ i → A i ∧ B i)))))
  where
  open import Data.Rational.Tactic.RingSolver using (solve-∀)
  q = ofℕ (Data.Nat.Base.suc n)
  q-nz = QP.pos⇒nonZero q {{ofℕ-suc-positive n}}
  u = 1/_ q {{q-nz}}
  g = given (weights (uniform n)) A B {{nz}}
  b = ofℕ (count B)
  rearrange : ∀ x y z → x ℚ.* (y ℚ.* z) ≡ y ℚ.* (x ℚ.* z)
  rearrange = solve-∀
  remove : ∀ x → q ℚ.* (u ℚ.* x) ≡ x
  remove x = trans (sym (QP.*-assoc q u x))
    (trans (cong (ℚ._* x) (QP.*-inverseʳ q {{q-nz}})) (QP.*-identityˡ x))
  cancel : ∀ {x y} → u ℚ.* x ≡ u ℚ.* y → x ≡ y
  cancel {x} {y} eq = trans (sym (remove x)) (trans (cong (q ℚ.*_) eq) (remove y))

module UniformCountExample where
  open import Data.Fin.Base using (zero; suc)
  open import Data.Bool.Base using (true; false)
  open import Data.Rational.Base using (_/_)
  open import Data.Integer.Base using (+_)

  A B : Fin 4 → Bool
  A zero = true
  A (suc zero) = false
  A (suc (suc zero)) = false
  A (suc (suc (suc zero))) = false
  B zero = true
  B (suc zero) = true
  B (suc (suc zero)) = true
  B (suc (suc (suc zero))) = false

  example : given (weights (uniform 3)) A B ≡ (+ 1 / 3)
  example = refl

  counted : given (weights (uniform 3)) A B ℚ.* ofℕ (count B) ≡
    ofℕ (count (λ i → A i ∧ B i))
  counted = uniform-given-count 3 A B
