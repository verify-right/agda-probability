{-# OPTIONS --safe --without-K #-}
-- Factorial moments of a count of events. If N(ω) = #{j : Aⱼ(ω)}, then
-- C(N(ω), k) is the elementary symmetric polynomial eₖ of the indicators
-- [Aⱼ(ω)] (`choose-weight`), so by linearity E[C(N, k)] is the sum over
-- k-element sets S of Pr[⋀_{j ∈ S} Aⱼ] (`factorial-moment`). With Markov's
-- inequality this gives C(t + 1, k)·Pr[N > t] ≤ E[C(N, k)]
-- (`factorial-markov`) for every k. None of this assumes independence.
-- Enlarging the events Aⱼ and B does not decrease S_k(A; B)
-- (`conjunction-sum-mono`), so the k-set sums may be bounded through
-- larger events, such as decoder failures through competitor events.
-- If every k-set has Pr[B ∧ ⋀_{j∈S} Aⱼ] ≤ q, then S_k(A; B) ≤ C(J, k)·q
-- (`conjunction-sum-bound`); sets are Boolean masks with k true entries.
open import Algebra.Bundles using (CommutativeSemiring)
module Probability.FactorialMoments {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<ᵇ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality as E using (_≡_)
open import Probability.Weights R
open import Probability.Joint R using (indicator-∧)
open import Probability.FixedWeight using (choose)
open import Relation.Binary.Reasoning.Setoid setoid

------------------------------------------------------------------------
-- Elementary symmetric polynomials.

-- eₖ(x₀, …, x_{J−1}), by eₖ₊₁(x₀, x′) = eₖ₊₁(x′) + x₀·eₖ(x′).
elementary : ∀ {J} → ℕ → (Fin J → Carrier) → Carrier
elementary zero x = 1#
elementary {zero} (suc k) x = 0#
elementary {suc J} (suc k) x = elementary (suc k) (λ j → x (suc j)) + x zero * elementary k (λ j → x (suc j))

-- The number of true entries.
count : ∀ {J} → (Fin J → Bool) → ℕ
count {zero} b = 0
count {suc J} b = (if b zero then 1 else 0) ℕ.+ count (λ j → b (suc j))
  where open import Data.Bool.Base using (if_then_else_)

-- ⋀_{j : s j} Aⱼ(ω), the conjunction over the set with mask s.
conj : ∀ {n J} → (Fin J → Fin n → Bool) → (Fin J → Bool) → Fin n → Bool
conj {J = zero} A s ω = true
conj {J = suc J} A s ω = (if s zero then A zero ω else true) ∧ conj (λ j → A (suc j)) (λ j → s (suc j)) ω
  where open import Data.Bool.Base using (if_then_else_)

------------------------------------------------------------------------
-- Joint-event sums.

-- S_k(A; B) = Σ_{|S| = k} Pr[B ∧ ⋀_{j ∈ S} Aⱼ], by the same recursion.
conjunction-sum : ∀ {n J} (w : Weights n) → ℕ → (Fin J → Fin n → Bool) → (Fin n → Bool) → Carrier
conjunction-sum w zero A B = Pr w B
conjunction-sum {J = zero} w (suc k) A B = 0#
conjunction-sum {J = suc J} w (suc k) A B = conjunction-sum w (suc k) (λ j → A (suc j)) B + conjunction-sum w k (λ j → A (suc j)) (λ ω → B ω ∧ A zero ω)

-- E[[B]·eₖ([A₀], …)] = S_k(A; B).
conjunction-sum-expectation : ∀ {n J} (w : Weights n) k (A : Fin J → Fin n → Bool) (B : Fin n → Bool) →
  E w (λ ω → indicator (B ω) * elementary k (λ j → indicator (A j ω))) ≈ conjunction-sum w k A B
conjunction-sum-expectation {n} w zero A B = E-cong {n} (λ _ → refl) (λ ω → *-identityʳ _)
conjunction-sum-expectation {n} {zero} w (suc k) A B = trans (E-cong {n} (λ _ → refl) (λ ω → zeroʳ _)) (E-zero w)
  where
  E-zero : ∀ (w : Weights n) → E w (λ _ → 0#) ≈ 0#
  E-zero w = trans (sum-cong-≋ {n} (λ i → zeroʳ (w i))) (sum-zero n)
conjunction-sum-expectation {n} {suc J} w (suc k) A B = begin
  E w (λ ω → indicator (B ω) * (e₊ ω + indicator (A zero ω) * e ω))
    ≈⟨ E-cong {n} (λ _ → refl) (λ ω → distribˡ _ _ _) ⟩
  E w (λ ω → indicator (B ω) * e₊ ω + indicator (B ω) * (indicator (A zero ω) * e ω))
    ≈⟨ E-+ w _ _ ⟩
  E w (λ ω → indicator (B ω) * e₊ ω) + E w (λ ω → indicator (B ω) * (indicator (A zero ω) * e ω))
    ≈⟨ +-cong (conjunction-sum-expectation w (suc k) A′ B)
         (trans (E-cong {n} (λ _ → refl) (λ ω → trans (sym (*-assoc _ _ _)) (*-cong (sym (indicator-∧ (B ω) (A zero ω))) refl)))
           (conjunction-sum-expectation w k A′ (λ ω → B ω ∧ A zero ω))) ⟩
  conjunction-sum w (suc k) A′ B + conjunction-sum w k A′ (λ ω → B ω ∧ A zero ω)
    ∎
  where
  A′ = λ j → A (suc j)
  e₊ = λ ω → elementary (suc k) (λ j → indicator (A′ j ω))
  e = λ ω → elementary k (λ j → indicator (A′ j ω))

------------------------------------------------------------------------
-- Binomial coefficients of counts.

open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-homo-+; ×-homo-1)

ofℕ : ℕ → Carrier
ofℕ k = k × 1#

-- C(#{j : bⱼ}, k) = eₖ([b₀], …, [b_{J−1}]).
choose-count : ∀ {J} (b : Fin J → Bool) k → ofℕ (choose (count b) k) ≈ elementary k (λ j → indicator (b j))
choose-count b zero = ×-homo-1 1#
choose-count {zero} b (suc k) = refl
choose-count {suc J} b (suc k) with b zero
... | true = begin
  ofℕ (choose W k ℕ.+ choose W (suc k))                ≈⟨ ×-homo-+ 1# (choose W k) (choose W (suc k)) ⟩
  ofℕ (choose W k) + ofℕ (choose W (suc k))            ≈⟨ +-comm _ _ ⟩
  ofℕ (choose W (suc k)) + ofℕ (choose W k)            ≈⟨ +-cong (choose-count b′ (suc k)) (trans (choose-count b′ k) (sym (*-identityˡ _))) ⟩
  elementary (suc k) x′ + 1# * elementary k x′         ∎
  where
  b′ = λ j → b (suc j)
  W = count b′
  x′ = λ j → indicator (b′ j)
... | false = trans (choose-count (λ j → b (suc j)) (suc k))
  (trans (sym (+-identityʳ _)) (+-cong refl (sym (zeroˡ (elementary k (λ j → indicator (b (suc j))))))))

-- The k-th factorial moment of N = #{j : Aⱼ}: E[C(N, k)] = Σ_{|S|=k} Pr[⋀_{j∈S} Aⱼ].
factorial-moment : ∀ {n J} (w : Weights n) (A : Fin J → Fin n → Bool) k →
  E w (λ ω → ofℕ (choose (count (λ j → A j ω)) k)) ≈ conjunction-sum w k A (λ _ → true)
factorial-moment {n} w A k = trans (E-cong {n} (λ _ → refl) (λ ω → trans (choose-count (λ j → A j ω) k) (sym (*-identityˡ _))))
  (conjunction-sum-expectation w k A (λ _ → true))

------------------------------------------------------------------------
-- Monotonicity of C(·, k).

choose-step : ∀ a k → choose a k ℕ.≤ choose (suc a) k
choose-step a zero = NP.≤-refl
choose-step a (suc k) = NP.m≤n+m (choose a (suc k)) (choose a k)

choose-mono : ∀ {a b} k → a ℕ.≤ b → choose a k ℕ.≤ choose b k
choose-mono {a} {b} k a≤b = E.subst (λ b → choose a k ℕ.≤ choose b k) (NP.m+[n∸m]≡n a≤b) (up (b ℕ.∸ a))
  where
  up : ∀ d → choose a k ℕ.≤ choose (a ℕ.+ d) k
  up zero = NP.≤-reflexive (E.cong (λ m → choose m k) (E.sym (NP.+-identityʳ a)))
  up (suc d) = NP.≤-trans (up d) (NP.≤-trans (choose-step (a ℕ.+ d) k) (NP.≤-reflexive (E.cong (λ m → choose m k) (E.sym (NP.+-suc a d)))))

------------------------------------------------------------------------
-- Factorial Markov bounds.

open import Probability.Order R using (Ordered; module Properties)

module Bounds {ℓ′} (O : Ordered ℓ′) where
  open Ordered O
  open Properties O

  ofℕ-nonneg : ∀ a → 0# ≤ ofℕ a
  ofℕ-nonneg zero = ≤-refl
  ofℕ-nonneg (suc a) = ≤-trans (≤-reflexive (sym (+-identityʳ 0#))) (+-mono 0≤1 (ofℕ-nonneg a))

  ofℕ-mono : ∀ {a b} → a ℕ.≤ b → ofℕ a ≤ ofℕ b
  ofℕ-mono {a} {b} a≤b = ≤-trans (≤-reflexive (sym (+-identityˡ (ofℕ a))))
    (≤-trans (+-mono (ofℕ-nonneg (b ℕ.∸ a)) ≤-refl)
      (≤-reflexive (trans (sym (×-homo-+ 1# (b ℕ.∸ a) a)) (reflexive (E.cong ofℕ (NP.m∸n+n≡m a≤b))))))

  -- C(t + 1, k)·Pr[N > t] ≤ E[C(N, k)] = Σ_{|S|=k} Pr[⋀_{j∈S} Aⱼ], for every k.
  factorial-markov : ∀ {n J} {w : Weights n} → Nonneg w → (A : Fin J → Fin n → Bool) (t k : ℕ) →
    ofℕ (choose (suc t) k) * Pr w (λ ω → t <ᵇ count (λ j → A j ω)) ≤ conjunction-sum w k A (λ _ → true)
  factorial-markov {w = w} nn A t k = ≤-trans
    (markov (λ ω → ofℕ (choose (N ω) k)) _ _ nn (λ ω → ofℕ-nonneg (choose (N ω) k)) large)
    (≤-reflexive (factorial-moment w A k))
    where
    N = λ ω → count (λ j → A j ω)
    large : ∀ ω → (t <ᵇ N ω) ≡ true → ofℕ (choose (suc t) k) ≤ ofℕ (choose (N ω) k)
    large ω e = ofℕ-mono (choose-mono k (NP.<ᵇ⇒< t (N ω) (E.subst Data.Bool.T (E.sym e) _)))
      where import Data.Bool

  private
    ∧-mono : ∀ {a b c d} → (a ≡ true → c ≡ true) → (b ≡ true → d ≡ true) → a ∧ b ≡ true → c ∧ d ≡ true
    ∧-mono {true} {true} f g _ rewrite f E.refl | g E.refl = E.refl

  -- S_k(A; B) ≤ S_k(A′; B′) when Aⱼ ⊆ A′ⱼ for every j and B ⊆ B′.
  conjunction-sum-mono : ∀ {n J} {w : Weights n} → Nonneg w → ∀ k {A A′ : Fin J → Fin n → Bool} {B B′ : Fin n → Bool} →
    (∀ j ω → A j ω ≡ true → A′ j ω ≡ true) → (∀ ω → B ω ≡ true → B′ ω ≡ true) →
    conjunction-sum w k A B ≤ conjunction-sum w k A′ B′
  conjunction-sum-mono nn zero hA hB = Pr-mono nn hB
  conjunction-sum-mono {J = zero} nn (suc k) hA hB = ≤-refl
  conjunction-sum-mono {J = suc J} nn (suc k) hA hB = +-mono
    (conjunction-sum-mono nn (suc k) (λ j → hA (suc j)) hB)
    (conjunction-sum-mono nn k (λ j → hA (suc j)) (λ ω → ∧-mono (hB ω) (hA zero ω)))

  private
    Pr-cong : ∀ {n} (w : Weights n) {f g : Fin n → Bool} → (∀ ω → f ω ≡ g ω) → Pr w f ≈ Pr w g
    Pr-cong {n} w h = E-cong {n} (λ _ → refl) (λ ω → reflexive (E.cong indicator (h ω)))

    ∧-true : ∀ b → b ∧ true ≡ b
    ∧-true false = E.refl
    ∧-true true = E.refl

    ∧-assoc : ∀ a b c → (a ∧ b) ∧ c ≡ a ∧ (b ∧ c)
    ∧-assoc false b c = E.refl
    ∧-assoc true b c = E.refl

    -- The mask with no true entry.
    none : ∀ {J} → Fin J → Bool
    none _ = false

    count-none : ∀ J → count (none {J}) ≡ 0
    count-none zero = E.refl
    count-none (suc J) = count-none J

    conj-none : ∀ {n J} (A : Fin J → Fin n → Bool) ω → conj A none ω ≡ true
    conj-none {J = zero} A ω = E.refl
    conj-none {J = suc J} A ω = conj-none (λ j → A (suc j)) ω

  -- If Pr[B ∧ ⋀_{j∈S} Aⱼ] ≤ q for every set S of k indices, then S_k(A; B) ≤ C(J, k)·q.
  conjunction-sum-bound : ∀ {n J} (w : Weights n) k (A : Fin J → Fin n → Bool) (B : Fin n → Bool) (q : Carrier) →
    (∀ s → count s ≡ k → Pr w (λ ω → B ω ∧ conj A s ω) ≤ q) →
    conjunction-sum w k A B ≤ ofℕ (choose J k) * q
  conjunction-sum-bound {J = J} w zero A B q h = ≤-trans
    (≤-reflexive (Pr-cong w (λ ω → E.trans (E.sym (∧-true (B ω))) (E.cong (B ω ∧_) (E.sym (conj-none A ω))))))
    (≤-trans (h none (count-none J)) (≤-reflexive (sym (trans (*-cong (×-homo-1 1#) refl) (*-identityˡ q)))))
  conjunction-sum-bound {J = zero} w (suc k) A B q h = ≤-reflexive (sym (zeroˡ q))
  conjunction-sum-bound {J = suc J} w (suc k) A B q h = ≤-trans
    (+-mono (conjunction-sum-bound w (suc k) A′ B q (λ s c → h (cons false s) c))
            (conjunction-sum-bound w k A′ (λ ω → B ω ∧ A zero ω) q
              (λ s c → ≤-trans (≤-reflexive (Pr-cong w (λ ω → ∧-assoc (B ω) (A zero ω) (conj A′ s ω))))
                                (h (cons true s) (E.cong suc c)))))
    (≤-reflexive (sym (trans (*-cong (×-homo-+ 1# (choose J k) (choose J (suc k))) refl)
      (trans (distribʳ q (ofℕ (choose J k)) (ofℕ (choose J (suc k)))) (+-comm _ _)))))
    where
    A′ = λ j → A (suc j)
    cons : Bool → (Fin J → Bool) → Fin (suc J) → Bool
    cons b s zero = b
    cons b s (suc j) = s j
