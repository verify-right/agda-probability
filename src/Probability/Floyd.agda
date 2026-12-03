{-# OPTIONS --safe --without-K #-}
-- Floyd's algorithm for sampling a k-element subset (Bentley and Floyd,
-- "Programming pearls: a sample of brilliance", CACM 30(9), 1987,
-- https://doi.org/10.1145/30401.315746), in the reflected form used by
-- HQC's SampleFixedWeightVect.
--
-- Subsets of {0, …, m} are bit vectors. Given a subset T of {1, …, m} and
-- a choice c ∈ {0, …, m}, `step` inserts c, or 0 if c is already in T.
-- `floyd k r` applies k steps, starting from the empty subset of r
-- positions; the i-th step from the end chooses among k + r − i values.
--
-- `floyd-count`: every subset S of weight k is produced by exactly k!
-- choice sequences, and other subsets by none. As there are
-- (k + r)!/r! sequences, uniform choices give the uniform distribution on
-- k-subsets. The proof inverts `step` (`step-inverse`): for each choice c
-- at most one T reaches S, and summing over c gives k + 1 preimages.
module Probability.Floyd where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_; _!)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; cons; tail; weight; weight-Pr)
open import Probability.Counting using (E; E-cong; E-scale; sum; indicator)

------------------------------------------------------------------------
-- Pointwise agreement of bit vectors, as a Boolean.

same : Bool → Bool → Bool
same a b = not (a xor b)

agree : ∀ {n} → Vector n → Vector n → Bool
agree {zero} u v = true
agree {suc n} u v = same (u zero) (v zero) ∧ agree (tail u) (tail v)

private
  ∧-split : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
  ∧-split {true} {true} _ = refl , refl

  same-sound : ∀ {a b} → same a b ≡ true → a ≡ b
  same-sound {false} {false} _ = refl
  same-sound {true} {true} _ = refl

  same-refl : ∀ a → same a a ≡ true
  same-refl false = refl
  same-refl true = refl

agree-sound : ∀ {n} (u v : Vector n) → agree u v ≡ true → ∀ i → u i ≡ v i
agree-sound {suc n} u v e zero = same-sound (proj₁ (∧-split e))
agree-sound {suc n} u v e (suc i) = agree-sound (tail u) (tail v) (proj₂ (∧-split {same (u zero) (v zero)} e)) i

agree-complete : ∀ {n} (u v : Vector n) → (∀ i → u i ≡ v i) → agree u v ≡ true
agree-complete {zero} u v e = refl
agree-complete {suc n} u v e rewrite e zero = trans (cong (_∧ agree (tail u) (tail v)) (same-refl (v zero)))
  (agree-complete (tail u) (tail v) (λ i → e (suc i)))

private
  -- Booleans with the same truth condition are equal.
  bool-ext : ∀ {a b} → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext {false} {false} _ _ = refl
  bool-ext {false} {true} _ g = g refl
  bool-ext {true} {false} f _ = sym (f refl)
  bool-ext {true} {true} _ _ = refl

  true≢false : true ≡ false → ∀ {A : Set} → A
  true≢false ()

agree-empty : ∀ {n} (S : Vector n) → agree (λ _ → false) S ≡ (weight S ≡ᵇ 0)
agree-empty {zero} S = refl
agree-empty {suc n} S with S zero
... | true = refl
... | false = agree-empty (tail S)

------------------------------------------------------------------------
-- The algorithm.

set unset : ∀ {n} → Vector n → Fin n → Vector n
set T j i = T i ∨ does (i ≟ j)
unset U j i = U i ∧ not (does (i ≟ j))

-- Insert c into T ⊆ {1, …, m}, or insert 0 if c ∈ T.
step : ∀ {m} → Vector m → Fin (suc m) → Vector (suc m)
step T zero = cons true T
step T (suc j) = if T j then cons true T else cons false (set T j)

Choices : ℕ → ℕ → Set
Choices zero r = ⊤
Choices (suc k) r = Fin (suc (k + r)) × Choices k r

floyd : ∀ k r → Choices k r → Vector (k + r)
floyd zero r _ = λ _ → false
floyd (suc k) r (c , cs) = step (floyd k r cs) c

------------------------------------------------------------------------
-- Inverting one step.

-- The choice c reaches S from some T iff `reach c S`, and then T = `pre c S`.
reach : ∀ {m} → Fin (suc m) → Vector (suc m) → Bool
reach c S = S c

pre : ∀ {m} → Fin (suc m) → Vector (suc m) → Vector m
pre zero S = tail S
pre (suc j) S = if S zero then tail S else unset (tail S) j

step-inverse : ∀ {m} (T : Vector m) c (S : Vector (suc m)) → agree (step T c) S ≡ reach c S ∧ agree T (pre c S)
step-inverse T zero S with S zero
... | true = refl
... | false = refl
step-inverse {m} T (suc j) S = cases (T j) (S zero) refl refl
  where
  agree-and : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  agree-and refl refl = refl

  unset-self : unset (tail S) j j ≡ false
  unset-self with j ≟ j
  ... | yes _ = BP.∧-zeroʳ (S (suc j))
  ... | no j≢j = ⊥-elim (j≢j refl)

  set-self : set T j j ≡ true
  set-self with j ≟ j
  ... | yes _ = BP.∨-zeroʳ (T j)
  ... | no j≢j = ⊥-elim (j≢j refl)

  forward : T j ≡ false → ∀ i → set T j i ≡ S (suc i) → T i ≡ unset (tail S) j i
  forward tj i e with i ≟ j
  ... | yes refl = trans tj (sym (BP.∧-zeroʳ (S (suc i))))
  ... | no _ = trans (sym (BP.∨-identityʳ (T i))) (trans e (sym (BP.∧-identityʳ (S (suc i)))))

  backward : S (suc j) ≡ true → ∀ i → T i ≡ unset (tail S) j i → set T j i ≡ S (suc i)
  backward sj i e with i ≟ j
  ... | yes refl = trans (BP.∨-zeroʳ (T i)) (sym sj)
  ... | no _ = trans (BP.∨-identityʳ (T i)) (trans e (BP.∧-identityʳ (S (suc i))))

  goal : Vector (suc m) → Vector m → Set
  goal V P = agree V S ≡ S (suc j) ∧ agree T P

  cases : ∀ a b → T j ≡ a → S zero ≡ b → goal (step T (suc j)) (pre (suc j) S)
  cases a b tj s₀ = subst₂ goal (sym (cong (λ x → if x then cons true T else cons false (set T j)) tj))
                                (sym (cong (λ x → if x then tail S else unset (tail S) j) s₀)) (main a b tj s₀)
    where
    open import Relation.Binary.PropositionalEquality using (subst₂)
    main : ∀ a b → T j ≡ a → S zero ≡ b →
      goal (if a then cons true T else cons false (set T j)) (if b then tail S else unset (tail S) j)
    main true true tj s₀ = bool-ext
      (λ e → let p = agree-sound (cons true T) S e in
        agree-and (trans (sym (p (suc j))) tj) (agree-complete T (tail S) (λ i → p (suc i))))
      (λ e → let q = agree-sound T (tail S) (proj₂ (∧-split {S (suc j)} e)) in
        agree-complete (cons true T) S λ { zero → sym s₀ ; (suc i) → q i })
    main true false tj s₀ = bool-ext
      (λ e → true≢false (trans (agree-sound (cons true T) S e zero) s₀))
      (λ e → true≢false (trans (sym tj) (trans (agree-sound T (unset (tail S) j) (proj₂ (∧-split {S (suc j)} e)) j) unset-self)))
    main false true tj s₀ = bool-ext
      (λ e → true≢false (sym (trans (agree-sound (cons false (set T j)) S e zero) s₀)))
      (λ e → let (sj , q) = ∧-split {S (suc j)} e in
             true≢false (trans (sym sj) (trans (sym (agree-sound T (tail S) q j)) tj)))
    main false false tj s₀ = bool-ext
      (λ e → let p = agree-sound (cons false (set T j)) S e in
        agree-and (trans (sym (p (suc j))) set-self)
          (agree-complete T (unset (tail S) j) (λ i → forward tj i (p (suc i)))))
      (λ e → let (sj , q) = ∧-split {S (suc j)} e in
        agree-complete (cons false (set T j)) S λ { zero → sym s₀ ; (suc i) → backward sj i (agree-sound T (unset (tail S) j) q i) })

------------------------------------------------------------------------
-- Weighted sums over choice sequences.

-- A weight for each choice at each range size: uniform choices have
-- weight 1, a biased choice procedure its number of preimages.
Family : Set
Family = ∀ m → Fin m → ℕ

uniform : Family
uniform _ _ = 1

Σ⟨_⟩ : Family → ∀ k r → (Choices k r → ℕ) → ℕ
Σ⟨ p ⟩ zero r g = g tt
Σ⟨ p ⟩ (suc k) r g = E (p (suc (k + r))) (λ c → Σ⟨ p ⟩ k r (λ cs → g (c , cs)))

Σ-cong : ∀ p k r {g h : Choices k r → ℕ} → (∀ cs → g cs ≡ h cs) → Σ⟨ p ⟩ k r g ≡ Σ⟨ p ⟩ k r h
Σ-cong p zero r e = e tt
Σ-cong p (suc k) r e = E-cong {w = p (suc (k + r))} {v = p (suc (k + r))} (λ _ → refl) (λ c → Σ-cong p k r (λ cs → e (c , cs)))

Σ-scale : ∀ p k r a (g : Choices k r → ℕ) → Σ⟨ p ⟩ k r (λ cs → a * g cs) ≡ a * Σ⟨ p ⟩ k r g
Σ-scale p zero r a g = refl
Σ-scale p (suc k) r a g = trans (E-cong {w = p (suc (k + r))} {v = p (suc (k + r))} (λ _ → refl) (λ c → Σ-scale p k r a (λ cs → g (c , cs))))
  (E-scale (p (suc (k + r))) a (λ c → Σ⟨ p ⟩ k r (λ cs → g (c , cs))))

------------------------------------------------------------------------
-- Floyd's theorem.

private
  indicator-∧ : ∀ a b → indicator (a ∧ b) ≡ indicator a * indicator b
  indicator-∧ false b = refl
  indicator-∧ true b = sym (NP.+-identityʳ (indicator b))

  sum-ones : ∀ {n} (f : Fin n → ℕ) → E (uniform n) f ≡ sum f
  sum-ones {zero} f = refl
  sum-ones {suc n} f = cong₂ _+_ (NP.+-identityʳ (f zero)) (sum-ones (λ i → f (suc i)))

  sum-cong : ∀ {n} {f g : Fin n → ℕ} → (∀ i → f i ≡ g i) → sum f ≡ sum g
  sum-cong {zero} e = refl
  sum-cong {suc n} e = cong₂ _+_ (e zero) (sum-cong (λ i → e (suc i)))

  sum-*ʳ : ∀ {n} (f : Fin n → ℕ) a → sum (λ i → f i * a) ≡ sum f * a
  sum-*ʳ {zero} f a = refl
  sum-*ʳ {suc n} f a = trans (cong (f zero * a +_) (sum-*ʳ (λ i → f (suc i)) a)) (sym (NP.*-distribʳ-+ a (f zero) _))

  -- Σⱼ [U j] = |U|.
  weight-sum : ∀ {n} (U : Vector n) → sum (λ j → indicator (U j)) ≡ weight U
  weight-sum U = trans (sum-cong (λ j → sym (NP.*-identityˡ (indicator (U j))))) (sym (weight-Pr U))

  weight-unset : ∀ {n} (U : Vector n) j → U j ≡ true → suc (weight (unset U j)) ≡ weight U
  weight-unset U zero e with U zero
  weight-unset U zero refl | true = cong suc (weight-cong (λ i → BP.∧-identityʳ (U (suc i))))
    where open import Probability.FixedWeight using (weight-cong)
  weight-unset {suc n} U (suc j) e with U zero
  ... | true = cong suc (trans (weight-unset (tail U) j e) refl)
  ... | false = weight-unset (tail U) j e

  -- Collecting the k + 1 preimages.
  collect : ∀ w k → suc w * (indicator (w ≡ᵇ k) * k !) ≡ indicator (suc w ≡ᵇ suc k) * suc k !
  collect w k with w ≡ᵇ k in eq
  ... | true rewrite NP.≡ᵇ⇒≡ w k (subst (λ b → Data.Bool.Base.T b) (sym eq) _) =
    trans (cong (suc k *_) (NP.*-identityˡ (k !))) (sym (NP.*-identityˡ (suc k !)))
    where import Data.Bool.Base
  ... | false = NP.*-zeroʳ (suc w)

  collect′ : ∀ w k → w * (indicator (w ≡ᵇ suc k) * k !) ≡ indicator (w ≡ᵇ suc k) * suc k !
  collect′ w k with w ≡ᵇ suc k in eq
  ... | true rewrite NP.≡ᵇ⇒≡ w (suc k) (subst (λ b → Data.Bool.Base.T b) (sym eq) _) =
    trans (cong (suc k *_) (NP.*-identityˡ (k !))) (sym (NP.*-identityˡ (suc k !)))
    where import Data.Bool.Base
  ... | false = NP.*-zeroʳ w

  -- Σ_c [S c]·[|pre c S| = k]·k! = [|S| = k + 1]·(k + 1)!.
  preimages : ∀ {m} k (S : Vector (suc m)) →
    sum (λ c → indicator (reach c S) * (indicator (weight (pre c S) ≡ᵇ k) * k !))
      ≡ indicator (weight S ≡ᵇ suc k) * suc k !
  preimages k S with S zero in s₀
  ... | true = trans (cong (1 * X +_) (trans (sum-*ʳ (λ j → indicator (S (suc j))) X) (cong (_* X) (weight-sum (tail S)))))
                 (trans (sym (NP.*-distribʳ-+ X 1 (weight (tail S)))) (collect (weight (tail S)) k))
    where X = indicator (weight (tail S) ≡ᵇ k) * k !
  ... | false = trans (sum-cong term) (trans (sum-*ʳ (λ j → indicator (S (suc j))) Y)
                 (trans (cong (_* Y) (weight-sum (tail S))) (collect′ (weight (tail S)) k)))
    where
    Y = indicator (weight (tail S) ≡ᵇ suc k) * k !
    term : ∀ j → indicator (S (suc j)) * (indicator (weight (unset (tail S) j) ≡ᵇ k) * k !) ≡ indicator (S (suc j)) * Y
    term j with S (suc j) in sj
    ... | false = refl
    ... | true = cong (λ w → 1 * (indicator (w ≡ᵇ suc k) * k !)) (weight-unset (tail S) j sj)

floyd-count : ∀ k r (S : Vector (k + r)) →
  Σ⟨ uniform ⟩ k r (λ cs → indicator (agree (floyd k r cs) S)) ≡ indicator (weight S ≡ᵇ k) * k !
floyd-count zero r S = trans (cong indicator (agree-empty S)) (sym (NP.*-identityʳ _))
floyd-count (suc k) r S =
  trans (E-cong {w = uniform (suc (k + r))} {v = uniform (suc (k + r))} (λ _ → refl) (λ c → trans (Σ-cong uniform k r (λ cs → trans (cong indicator (step-inverse (floyd k r cs) c S))
                                                                  (indicator-∧ (reach c S) _)))
                                     (trans (Σ-scale uniform k r (indicator (reach c S)) _)
                                       (cong (indicator (reach c S) *_) (floyd-count k r (pre c S))))))
    (trans (sum-ones (λ c → indicator (reach c S) * (indicator (weight (pre c S) ≡ᵇ k) * k !))) (preimages k S))

------------------------------------------------------------------------
-- Domination of choice families.

open import Data.Nat.Base using (_≤_; z≤n)
open import Probability.Counting using (dominated; E-mono; nonneg)

-- The product of per-step factors τ (suc (k + r)), …, τ (suc r).
product : (ℕ → ℕ) → ℕ → ℕ → ℕ
product τ zero r = 1
product τ (suc k) r = τ (suc (k + r)) * product τ k r

-- If each choice weight is at most τ M times another, sums over choice
-- sequences are at most the product of the factors times the other sum.
Σ-dominated : ∀ (p q : Family) (τ : ℕ → ℕ) → (∀ M c → p M c ≤ τ M * q M c) →
  ∀ k r (g : Choices k r → ℕ) → Σ⟨ p ⟩ k r g ≤ product τ k r * Σ⟨ q ⟩ k r g
Σ-dominated p q τ h zero r g = NP.≤-reflexive (sym (NP.+-identityʳ (g tt)))
Σ-dominated p q τ h (suc k) r g =
  NP.≤-trans (E-mono {w = p M} (nonneg (p M)) (λ c → Σ-dominated p q τ h k r (λ cs → g (c , cs))))
    (NP.≤-trans (dominated {w = p M} {v = q M} (τ M) (h M) (λ c → product τ k r * Σ⟨ q ⟩ k r (λ cs → g (c , cs))) (λ _ → z≤n))
      (NP.≤-reflexive (trans (cong (τ M *_) (E-scale (q M) (product τ k r) (λ c → Σ⟨ q ⟩ k r (λ cs → g (c , cs)))))
        (sym (NP.*-assoc (τ M) (product τ k r) _)))))
  where M = suc (k + r)

-- If each choice weight is at least σ M times another, so are the sums.
Σ-dominating : ∀ (p q : Family) (σ : ℕ → ℕ) → (∀ M c → σ M * q M c ≤ p M c) →
  ∀ k r (g : Choices k r → ℕ) → product σ k r * Σ⟨ q ⟩ k r g ≤ Σ⟨ p ⟩ k r g
Σ-dominating p q σ h zero r g = NP.≤-reflexive (NP.+-identityʳ (g tt))
Σ-dominating p q σ h (suc k) r g =
  NP.≤-trans (NP.≤-reflexive (trans (NP.*-assoc (σ M) (product σ k r) _)
      (trans (cong (σ M *_) (sym (E-scale (q M) (product σ k r) (λ c → Σ⟨ q ⟩ k r (λ cs → g (c , cs))))))
        (sym (E-weights (q M) (σ M) F)))))
    (NP.≤-trans (NP.≤-trans (dominated {w = λ c → σ M * q M c} {v = p M} 1 (λ c → NP.≤-trans (h M c) (NP.≤-reflexive (sym (NP.*-identityˡ (p M c))))) F (λ _ → z≤n))
                  (NP.≤-reflexive (NP.*-identityˡ _)))
      (E-mono {w = p M} (nonneg (p M)) (λ c → Σ-dominating p q σ h k r (λ cs → g (c , cs)))))
  where
  M = suc (k + r)
  F = λ c → product σ k r * Σ⟨ q ⟩ k r (λ cs → g (c , cs))
  open import Probability.Counting using (E-weights)
