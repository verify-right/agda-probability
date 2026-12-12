{-# OPTIONS --safe --without-K #-}
-- Finite probability distributions with exact rational probabilities.
-- A distribution on Fin n is a weight vector with nonnegative entries and
-- total 1. Distributions are equal when their weights are equal, which is
-- decidable. Statistical distance is ½Σᵢ|wᵢ − vᵢ|.
module Probability.Rational where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; ½; _≤_; ∣_∣; 1/_; nonNegative; positive)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable using (does; yes; no)
import Relation.Nullary
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)

semiring = CommutativeRing.commutativeSemiring QP.+-*-commutativeRing
open import Probability.Weights semiring public
open import Probability.Order semiring using (Ordered; module Properties)

ordered : Ordered 0ℓ
ordered = record
  { _≤_ = _≤_
  ; ≤-reflexive = QP.≤-reflexive
  ; ≤-trans = QP.≤-trans
  ; +-mono = QP.+-mono-≤
  ; *-mono-nonneg = λ {w} 0≤w x≤y → QP.*-monoˡ-≤-nonNeg w {{nonNegative 0≤w}} x≤y
  ; 0≤1 = QP.nonNegative⁻¹ 1ℚ
  }

open Properties ordered public

open E.≡-Reasoning

------------------------------------------------------------------------
-- Natural numbers in ℚ, and counting.

ofℕ : ℕ → ℚ
ofℕ zero = 0ℚ
ofℕ (suc n) = 1ℚ ℚ.+ ofℕ n

ofℕ-nonneg : ∀ n → 0ℚ ≤ ofℕ n
ofℕ-nonneg zero = QP.≤-refl
ofℕ-nonneg (suc n) = subst (_≤ 1ℚ ℚ.+ ofℕ n) (QP.+-identityʳ 0ℚ) (QP.+-mono-≤ (QP.nonNegative⁻¹ 1ℚ) (ofℕ-nonneg n))

ofℕ-suc-positive : ∀ n → ℚ.Positive (ofℕ (suc n))
ofℕ-suc-positive n = QP.pos+nonNeg⇒pos 1ℚ (ofℕ n) {{nonNegative (ofℕ-nonneg n)}}

-- The number of outcomes in an event.
count : ∀ {n} → (Fin n → Bool) → ℕ
count {zero} event = 0
count {suc n} event = (if event zero then 1 else 0) ℕ.+ count (λ i → event (suc i))
  where open import Data.Bool.Base using (if_then_else_)

-- Σᵢ [eventᵢ] = count event, in ℚ.
sum-indicator : ∀ {n} (event : Fin n → Bool) → sum (λ i → indicator (event i)) ≡ ofℕ (count event)
sum-indicator {zero} event = refl
sum-indicator {suc n} event with event zero
... | true = cong (1ℚ ℚ.+_) (sum-indicator (λ i → event (suc i)))
... | false = trans (QP.+-identityˡ _) (sum-indicator (λ i → event (suc i)))

count-all : ∀ n → count {n} (λ _ → true) ≡ n
count-all zero = refl
count-all (suc n) = cong suc (count-all n)

-- Constant weights a: E[f] = a·Σ f, written as a·E_1[f].
E-constant : ∀ {n} a (f : Fin n → ℚ) → E (λ _ → a) f ≡ a ℚ.* E (λ _ → 1ℚ) f
E-constant {n} a f = trans (E-cong {n} {λ _ → a} {λ _ → a ℚ.* 1ℚ} {f} {f} (λ _ → sym (QP.*-identityʳ a)) (λ _ → refl)) (E-weights {n} (λ _ → 1ℚ) a f)

------------------------------------------------------------------------
-- Distributions.

record Distribution (n : ℕ) : Set where
  field
    weights : Weights n
    nonneg : Nonneg weights
    normalized : total weights ≡ 1ℚ
open Distribution public

-- The point mass.
point : ∀ {n} → Fin n → Distribution n
point i = record
  { weights = pure i
  ; nonneg = λ j → indicator-like i j
  ; normalized = E-pure i (λ _ → 1ℚ) }
  where
  indicator-like : ∀ {n} (i j : Fin n) → 0ℚ ≤ I i j
  indicator-like zero zero = QP.nonNegative⁻¹ 1ℚ
  indicator-like zero (suc j) = QP.≤-refl
  indicator-like (suc i) zero = QP.≤-refl
  indicator-like (suc i) (suc j) = indicator-like i j

-- Stochastic kernels: every row is a distribution.
Stochastic : ∀ {n m} → Matrix n m → Set
Stochastic K = ∀ i → Nonneg (K i) × total (K i) ≡ 1ℚ
  where open import Data.Product.Base using (_×_)

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)

-- Bind preserves distributions.
bind : ∀ {n m} → Distribution n → (K : Matrix n m) → Stochastic K → Distribution m
bind {n} {m} d K s = record
  { weights = weights d >>= K
  ; nonneg = λ j → E-nonneg (nonneg d) (λ i → proj₁ (s i) j)
  ; normalized = begin
      total (weights d >>= K)              ≡⟨ E-bind (weights d) K (λ _ → 1ℚ) ⟩
      E (weights d) (K ▷ λ _ → 1ℚ)         ≡⟨ E-cong {n} {weights d} {weights d} (λ i → refl) (λ i → proj₂ (s i)) ⟩
      total (weights d)                    ≡⟨ normalized d ⟩
      1ℚ                                   ∎ }

deterministic-stochastic : ∀ {n m} (f : Fin n → Fin m) → Stochastic (deterministic f)
deterministic-stochastic f i = nonneg (point (f i)) , normalized (point (f i))

pushforward : ∀ {n m} → (Fin n → Fin m) → Distribution n → Distribution m
pushforward f d = bind d (deterministic f) (deterministic-stochastic f)

-- Pointwise equal deterministic maps induce equal weights.
pushforward-cong : ∀ {n m} {f g : Fin n → Fin m} → (∀ i → f i ≡ g i) →
  ∀ (d : Distribution n) j → weights (pushforward f d) j ≡ weights (pushforward g d) j
pushforward-cong {n} eq d j = E-cong {n} {weights d} {weights d}
  (λ _ → refl) (λ i → cong (λ z → I z j) (eq i))

-- The uniform distribution on Fin (suc n).
uniform : ∀ n → Distribution (suc n)
uniform n = record
  { weights = λ _ → u
  ; nonneg = λ _ → QP.nonNegative⁻¹ u {{QP.pos⇒nonNeg u {{QP.1/pos⇒pos (ofℕ (suc n)) {{ofℕ-suc-positive n}}}}}}
  ; normalized = begin
      E {suc n} (λ _ → u) (λ _ → 1ℚ)    ≡⟨ E-constant {suc n} u (λ _ → 1ℚ) ⟩
      u ℚ.* E {suc n} (λ _ → 1ℚ) (λ _ → 1ℚ)
        ≡⟨ cong (u ℚ.*_) (trans (sum-cong-≋ {suc n} (λ _ → QP.*-identityˡ 1ℚ)) (sum-indicator {suc n} (λ _ → true))) ⟩
      u ℚ.* ofℕ (count {suc n} (λ _ → true)) ≡⟨ cong (λ k → u ℚ.* ofℕ k) (count-all (suc n)) ⟩
      u ℚ.* ofℕ (suc n)                 ≡⟨ QP.*-inverseˡ (ofℕ (suc n)) {{pos⇒nonZero}} ⟩
      1ℚ                                ∎ }
  where
  instance pos = ofℕ-suc-positive n
  pos⇒nonZero = QP.pos⇒nonZero (ofℕ (suc n))
  u = 1/_ (ofℕ (suc n)) {{pos⇒nonZero}}

-- Under the uniform distribution, Pr[event] = count / size.
uniform-Pr : ∀ n (event : Fin (suc n) → Bool) →
  Pr (weights (uniform n)) event ≡ (1/_ (ofℕ (suc n)) {{QP.pos⇒nonZero (ofℕ (suc n)) {{ofℕ-suc-positive n}}}}) ℚ.* ofℕ (count event)
uniform-Pr n event = trans (E-constant u (λ i → indicator (event i)))
  (cong (u ℚ.*_) (trans (sum-cong-≋ {suc n} (λ i → QP.*-identityˡ (indicator (event i)))) (sum-indicator event)))
  where u = 1/_ (ofℕ (suc n)) {{QP.pos⇒nonZero (ofℕ (suc n)) {{ofℕ-suc-positive n}}}}

------------------------------------------------------------------------
-- Variance and Chebyshev's inequality.

private
  square-abs : ∀ x → ∣ x ∣ ℚ.* ∣ x ∣ ≡ x ℚ.* x
  square-abs x with QP.≤-total 0ℚ x
  ... | inj₁ 0≤x = cong (λ y → y ℚ.* y) (QP.0≤p⇒∣p∣≡p 0≤x)
  ... | inj₂ x≤0 = trans (cong (λ y → y ℚ.* y) (trans (sym (QP.∣-p∣≡∣p∣ x)) (QP.0≤p⇒∣p∣≡p (QP.neg-antimono-≤ x≤0))))
      (neg-square x)
    where
    neg-square : ∀ x → ℚ.- x ℚ.* ℚ.- x ≡ x ℚ.* x
    neg-square = solve-∀

  square-nonneg : ∀ x → 0ℚ ≤ x ℚ.* x
  square-nonneg x = subst (0ℚ ≤_) (square-abs x) (QP.≤-trans (QP.≤-reflexive (sym (QP.*-zeroˡ ∣ x ∣)))
    (QP.*-monoʳ-≤-nonNeg ∣ x ∣ {{nonNegative (QP.0≤∣p∣ x)}} (QP.0≤∣p∣ x)))

  -- 0 ≤ a ≤ |x| implies a² ≤ x².
  square-mono : ∀ {a} x → 0ℚ ≤ a → a ≤ ∣ x ∣ → a ℚ.* a ≤ x ℚ.* x
  square-mono {a} x 0≤a a≤x = subst (a ℚ.* a ≤_) (square-abs x)
    (QP.≤-trans (QP.*-monoˡ-≤-nonNeg a {{nonNegative 0≤a}} a≤x)
                (QP.*-monoʳ-≤-nonNeg ∣ x ∣ {{nonNegative (QP.0≤∣p∣ x)}} a≤x))

dec-true : ∀ {p} {P : Set p} (d : Relation.Nullary.Dec P) → does d ≡ true → P
dec-true (yes p) _ = p

mean : ∀ {n} → Distribution n → (Fin n → ℚ) → ℚ
mean d f = E (weights d) f

variance : ∀ {n} → Distribution n → (Fin n → ℚ) → ℚ
variance d f = E (weights d) (λ i → (f i ℚ.- mean d f) ℚ.* (f i ℚ.- mean d f))

-- a²·Pr[|f − E f| ≥ a] ≤ Var f.
chebyshev : ∀ {n} (d : Distribution n) (f : Fin n → ℚ) a → 0ℚ ≤ a →
  a ℚ.* a ℚ.* Pr (weights d) (λ i → does (a QP.≤? ∣ f i ℚ.- mean d f ∣)) ≤ variance d f
chebyshev d f a 0≤a = markov g _ (a ℚ.* a) (nonneg d) (λ i → square-nonneg (f i ℚ.- mean d f)) large
  where
  g : Fin _ → ℚ
  g i = (f i ℚ.- mean d f) ℚ.* (f i ℚ.- mean d f)
  large : ∀ i → does (a QP.≤? ∣ f i ℚ.- mean d f ∣) ≡ true → a ℚ.* a ≤ g i
  large i h = square-mono (f i ℚ.- mean d f) 0≤a (dec-true (a QP.≤? ∣ f i ℚ.- mean d f ∣) h)

------------------------------------------------------------------------
-- A finite mixture is bounded by the largest conditional value.

maximum : ∀ {n} → (Fin (suc n) → ℚ) → ℚ
maximum {zero} f = f zero
maximum {suc n} f = f zero ℚ.⊔ maximum (λ i → f (suc i))

bounded-by-maximum : ∀ {n} (f : Fin (suc n) → ℚ) i → f i ≤ maximum f
bounded-by-maximum {zero} f zero = QP.≤-refl
bounded-by-maximum {suc n} f zero = QP.p≤p⊔q (f zero) _
bounded-by-maximum {suc n} f (suc i) = QP.≤-trans
  (bounded-by-maximum (λ j → f (suc j)) i) (QP.p≤q⊔p (f zero) _)


expectation-maximum : ∀ {n} (d : Distribution (suc n)) f → E (weights d) f ≤ maximum f
expectation-maximum d f = E-upper (maximum f) (nonneg d) (normalized d) (bounded-by-maximum f)

-- Natural-number embedding preserves strict order.
ofℕ-strict : ∀ {a b} → a ℕ.< b → ofℕ a ℚ.< ofℕ b
ofℕ-strict {zero} {suc b} le = QP.positive⁻¹ (ofℕ (suc b)) {{ofℕ-suc-positive b}}
ofℕ-strict {suc a} {suc b} (s≤s le) = QP.+-monoʳ-< 1ℚ (ofℕ-strict le)
