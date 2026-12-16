{-# OPTIONS --safe --without-K #-}
-- Joint weights on Fin n × Fin m (matrices), marginalization, the law of
-- total probability over a finite partition, and independence. Over any
-- commutative semiring, so the statements hold for counts and for
-- probabilities; nothing is divided.
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.Joint {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Probability.Weights R
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Sums of expectations.

E-sum : ∀ {n K} (w : Weights n) (g : Fin K → Fin n → Carrier) →
  E w (λ i → sum (λ k → g k i)) ≈ sum (λ k → E w (g k))
E-sum {n} {K} w g = begin
  sum (λ i → w i * sum (λ k → g k i))  ≈⟨ sum-cong-≋ {n} (λ i → *-distribˡ-sum {K} (w i) (λ k → g k i)) ⟩
  sum (λ i → sum (λ k → w i * g k i))  ≈⟨ ∑-comm {n} {K} (λ i k → w i * g k i) ⟩
  sum (λ k → sum (λ i → w i * g k i))  ∎

-- Independent expectations commute (Fubini).
E-swap : ∀ {n K} (w : Weights n) (v : Weights K) (f : Fin n → Fin K → Carrier) →
  E w (λ i → E v (f i)) ≈ E v (λ k → E w (λ i → f i k))
E-swap {n} {K} w v f = trans (E-sum w (λ k i → v k * f i k))
  (sum-cong-≋ {K} (λ k → E-scale w (v k) (λ i → f i k)))

indicator-∧ : ∀ a b → indicator (a ∧ b) ≈ indicator a * indicator b
indicator-∧ true b = sym (*-identityˡ _)
indicator-∧ false b = sym (zeroˡ _)

------------------------------------------------------------------------
-- Total probability: Pr[A] = Σₖ Pr[A ∧ part = k].

-- [a] = Σₖ [a ∧ p = k].
indicator-partition : ∀ {K} a (p : Fin K) → indicator a ≈ sum (λ k → indicator (a ∧ does (p ≟ k)))
indicator-partition {K} a p = sym (begin
  sum (λ k → indicator (a ∧ does (p ≟ k)))        ≈⟨ sum-cong-≋ {K} (λ k → indicator-∧ a (does (p ≟ k))) ⟩
  sum (λ k → indicator a * indicator (does (p ≟ k))) ≈⟨ sum-cong-≋ {K} (λ k → *-cong refl (reflexive (E.sym (I-decide p k)))) ⟩
  sum (λ k → indicator a * I p k)                 ≈⟨ sum-cong-≋ {K} (λ k → *-comm _ _) ⟩
  sum (λ k → I p k * indicator a)                 ≈⟨ delta-left p (λ _ → indicator a) ⟩
  indicator a                                     ∎)

-- Total expectation: E[f] = Σₖ E[f·[part = k]].
total-expectation : ∀ {n K} (w : Weights n) (f : Fin n → Carrier) (part : Fin n → Fin K) →
  E w f ≈ sum (λ k → E w (λ i → f i * indicator (does (part i ≟ k))))
total-expectation {n} {K} w f part = trans (E-cong {n} (λ _ → refl) (λ i → begin
    f i                                                     ≈⟨ *-identityʳ (f i) ⟨
    f i * indicator true                                    ≈⟨ *-cong refl (indicator-partition true (part i)) ⟩
    f i * sum (λ k → indicator (does (part i ≟ k)))         ≈⟨ *-distribˡ-sum {K} (f i) _ ⟩
    sum (λ k → f i * indicator (does (part i ≟ k)))         ∎))
  (E-sum w (λ k i → f i * indicator (does (part i ≟ k))))

total-probability : ∀ {n K} (w : Weights n) (A : Fin n → Bool) (part : Fin n → Fin K) →
  Pr w A ≈ sum (λ k → Pr w (λ i → A i ∧ does (part i ≟ k)))
total-probability {n} {K} w A part = trans (total-expectation w (λ i → indicator (A i)) part)
  (sum-cong-≋ {K} (λ k → E-cong {n} (λ _ → refl) (λ i → sym (indicator-∧ (A i) (does (part i ≟ k))))))

------------------------------------------------------------------------
-- Marginals.

E₂-first : ∀ {n m} (C : Matrix n m) (f : Fin n → Carrier) → E₂ C (λ i _ → f i) ≈ E (first C) f
E₂-first {n} {m} C f = sum-cong-≋ {n} (λ i → sym (*-distribʳ-sum {m} (f i) (C i)))

E₂-second : ∀ {n m} (C : Matrix n m) (g : Fin m → Carrier) → E₂ C (λ _ j → g j) ≈ E (second C) g
E₂-second {n} {m} C g = trans (∑-comm {n} {m} (λ i j → C i j * g j))
  (sum-cong-≋ {m} (λ j → sym (*-distribʳ-sum {n} (g j) (λ i → C i j))))

------------------------------------------------------------------------
-- Independence.

-- Under a product, expectations of products factor:
-- E_{w⊗v}[f(i)·g(j)] = E_w[f]·E_v[g].
E₂-⊗-product : ∀ {n m} (w : Weights n) (v : Weights m) f g →
  E₂ (w ⊗ v) (λ i j → f i * g j) ≈ E w f * E v g
E₂-⊗-product {n} {m} w v f g = begin
  E₂ (w ⊗ v) (λ i j → f i * g j)       ≈⟨ E₂-⊗ w v (λ i j → f i * g j) ⟩
  E w (λ i → E v (λ j → f i * g j))    ≈⟨ E-cong {n} (λ _ → refl) (λ i → E-scale v (f i) g) ⟩
  E w (λ i → f i * E v g)              ≈⟨ sum-cong-≋ {n} (λ i → sym (*-assoc _ _ _)) ⟩
  sum (λ i → w i * f i * E v g)        ≈⟨ *-distribʳ-sum {n} (E v g) (λ i → w i * f i) ⟨
  E w f * E v g                        ∎

-- A joint weight is a product of its marginals.
Independent : ∀ {n m} → Matrix n m → Set ℓ
Independent C = ∀ i j → C i j ≈ first C i * second C j

E₂-independent : ∀ {n m} (C : Matrix n m) → Independent C → ∀ f g →
  E₂ C (λ i j → f i * g j) ≈ E (first C) f * E (second C) g
E₂-independent {n} {m} C ind f g = trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → *-cong (ind i j) refl)))
  (E₂-⊗-product (first C) (second C) f g)

-- Events on separate coordinates: Pr[A(i) ∧ B(j)] = Pr[A]·Pr[B].
Pr-independent : ∀ {n m} (C : Matrix n m) → Independent C → ∀ (A : Fin n → Bool) (B : Fin m → Bool) →
  E₂ C (λ i j → indicator (A i ∧ B j)) ≈ Pr (first C) A * Pr (second C) B
Pr-independent {n} {m} C ind A B = trans (sum-cong-≋ {n} (λ i → sum-cong-≋ {m} (λ j → *-cong refl (indicator-∧ (A i) (B j)))))
  (E₂-independent C ind (λ i → indicator (A i)) (λ j → indicator (B j)))

second-⊗ : ∀ {n m} (w : Weights n) (v : Weights m) j → second (w ⊗ v) j ≈ total w * v j
second-⊗ {n} w v j = trans (sym (*-distribʳ-sum {n} (v j) w)) (*-cong (sum-cong-≋ {n} (λ i → sym (*-identityʳ _))) refl)

⊗-independent-total : ∀ {n m} (w : Weights n) (v : Weights m) → total w ≈ 1# → total v ≈ 1# → Independent (w ⊗ v)
⊗-independent-total {n} {m} w v tw tv i j = sym (*-cong (trans (first-⊗ w v i) (trans (*-cong refl tv) (*-identityʳ _)))
  (trans (second-⊗ w v j) (trans (*-cong tw refl) (*-identityˡ _))))
