{-# OPTIONS --safe --without-K #-}
-- First-order stochastic dominance for nonnegative weights on a list of
-- states with a relation _⊑_ ("x ⊑ y": y is at least as large as x).
--
-- p′ dominates p over xs (`Dominated`) when every upward-closed event has
-- at least as much p′-mass as p-mass. Then (`dominance`)
--   E_p[g] ≤ E_p′[g]  for every monotone g : A → ℕ,
-- proved by the layer-cake identity g(x) = Σ_{c < B} [c < g(x)], whose
-- layers {x : c < g(x)} are upward closed.
-- For independent coordinates with laws pᵢ, p′ᵢ (`E⃗`, iterated
-- expectation), if each p′ᵢ dominates pᵢ, then (`hybrid`)
--   E⃗ p f ≤ E⃗ p′ f  for every f monotone in each coordinate,
-- by replacing one coordinate at a time (Fubini, `E⃗-mix`). Monotonicity
-- under replacing any single coordinate suffices (`coordinatewise`).
-- On a total preorder, upward-closed events over xs are threshold events
-- {x : σ ⊑ x} or empty, so dominance follows from the threshold
-- inequalities alone (`Chain.thresholds`).
--
-- References: M. Shaked, J. G. Shanthikumar, Stochastic Orders, Springer
-- (2007), doi:10.1007/978-0-387-34675-5: Section 1.A (the usual stochastic
-- order and its characterization by increasing functions) and Section 6.B
-- (the multivariate usual stochastic order, defined through upper sets).
-- The hybrid argument is the proof of Proposition 6 of ePrint 2026/656
-- (errors-and-erasures decoding for HQC).
module Probability.Dominance {A : Set} (_⊑_ : A → A → Set) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; _<ᵇ_; _⊓_; z≤n)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Vec.Base using (Vec; []; _∷_; _[_]≔_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.ListTotals using (total-scale)
open import Probability.Finite using (total-swap; total-mono; total-zero)
import Algebra.Properties.CommutativeSemigroup NP.*-commutativeSemigroup as Mul

Upward : (A → Bool) → Set
Upward U = ∀ {x y} → x ⊑ y → U x ≡ true → U y ≡ true

Monotone : (A → ℕ) → Set
Monotone g = ∀ {x y} → x ⊑ y → g x ≤ g y

-- The p-mass of the event U, over the states listed in xs.
mass : List A → (A → ℕ) → (A → Bool) → ℕ
mass xs p U = total (λ x → if U x then p x else 0) xs

-- E_p[g] over the states listed in xs.
expect : List A → (A → ℕ) → (A → ℕ) → ℕ
expect xs p g = total (λ x → p x * g x) xs

-- p′ dominates p: every upward-closed event has at least as much p′-mass.
Dominated : List A → (A → ℕ) → (A → ℕ) → Set
Dominated xs p p′ = ∀ U → Upward U → mass xs p U ≤ mass xs p′ U

private
  T→≡ : ∀ {b} → T b → b ≡ true
  T→≡ {true} _ = refl

  ≡→T : ∀ {b} → b ≡ true → T b
  ≡→T refl = tt

  total-cong-All : ∀ {u v : A → ℕ} ys → All (λ x → u x ≡ v x) ys → total u ys ≡ total v ys
  total-cong-All [] [] = refl
  total-cong-All (y ∷ ys) (e ∷ es) = cong₂ _+_ e (total-cong-All ys es)

  -- Layers c = b − 1, …, 1, 0.
  layers : ℕ → List ℕ
  layers zero = []
  layers (suc b) = b ∷ layers b

  -- #{c < b : c < n} = n ⊓ b.
  below : ∀ n b → total (λ c → if c <ᵇ n then 1 else 0) (layers b) ≡ n ⊓ b
  below n zero = sym (NP.⊓-zeroʳ n)
  below n (suc b) with b <ᵇ n in eq
  ... | true = trans (cong suc (trans (below n b) (NP.m≥n⇒m⊓n≡n (NP.<⇒≤ b<n)))) (sym (NP.m≥n⇒m⊓n≡n b<n))
    where b<n : b < n
          b<n = NP.<ᵇ⇒< b n (≡→T eq)
  ... | false = trans (below n b) (trans (NP.m≤n⇒m⊓n≡m n≤b) (sym (NP.m≤n⇒m⊓n≡m (NP.m≤n⇒m≤1+n n≤b))))
    where n≤b : n ≤ b
          n≤b = NP.≮⇒≥ (λ b<n → subst T eq (NP.<⇒<ᵇ b<n))

  -- Every listed value is at most the total.
  bounded : ∀ (g : A → ℕ) ys → All (λ x → g x ≤ total g ys) ys
  bounded g [] = []
  bounded g (y ∷ ys) = NP.m≤m+n (g y) (total g ys) ∷ All.map (λ le → NP.≤-trans le (NP.m≤n+m (total g ys) (g y))) (bounded g ys)

  gate : ∀ b p → p * (if b then 1 else 0) ≡ (if b then p else 0)
  gate true p = NP.*-identityʳ p
  gate false p = NP.*-zeroʳ p

-- Layer cake: E_p[g] = Σ_{c < B} p{x : c < g(x)}, B = Σ_{x ∈ xs} g(x).
layer-cake : ∀ xs p (g : A → ℕ) →
  expect xs p g ≡ total (λ c → mass xs p (λ x → c <ᵇ g x)) (layers (total g xs))
layer-cake xs p g = begin
  total (λ x → p x * g x) xs
    ≡⟨ total-cong-All xs (All.map (λ le → cong (p _ *_) (sym (trans (below (g _) B) (NP.m≤n⇒m⊓n≡m le)))) (bounded g xs)) ⟩
  total (λ x → p x * total (λ c → if c <ᵇ g x then 1 else 0) (layers B)) xs
    ≡⟨ total-cong (λ x → trans (sym (total-scale (p x) _ (layers B))) (total-cong (λ c → gate (c <ᵇ g x) (p x)) (layers B))) xs ⟩
  total (λ x → total (λ c → if c <ᵇ g x then p x else 0) (layers B)) xs
    ≡⟨ total-swap (λ x c → if c <ᵇ g x then p x else 0) xs (layers B) ⟩
  total (λ c → mass xs p (λ x → c <ᵇ g x)) (layers B) ∎
  where open Relation.Binary.PropositionalEquality.≡-Reasoning
        B = total g xs
        import Relation.Binary.PropositionalEquality

-- The layers of a monotone function are upward closed.
layer-upward : ∀ {g} → Monotone g → ∀ c → Upward (λ x → c <ᵇ g x)
layer-upward mono c x⊑y e = T→≡ (NP.<⇒<ᵇ (NP.<-≤-trans (NP.<ᵇ⇒< _ _ (≡→T e)) (mono x⊑y)))

dominance : ∀ xs {p p′} → Dominated xs p p′ → ∀ {g} → Monotone g → expect xs p g ≤ expect xs p′ g
dominance xs {p} {p′} d {g} mono =
  subst₂ _≤_ (sym (layer-cake xs p g)) (sym (layer-cake xs p′ g))
    (total-mono (λ c → d (λ x → c <ᵇ g x) (layer-upward mono c)) (layers (total g xs)))
  where open import Relation.Binary.PropositionalEquality using (subst₂)

------------------------------------------------------------------------
-- Independent coordinates.

module Coordinates (xs : List A) where

  -- Iterated expectation: coordinate i has law p i, independently.
  E⃗ : ∀ {k} → (Fin k → A → ℕ) → (Vec A k → ℕ) → ℕ
  E⃗ {zero} p f = f []
  E⃗ {suc k} p f = expect xs (p zero) (λ x → E⃗ (p ∘ suc) (λ v → f (x ∷ v)))

  -- Monotone in each coordinate.
  MonotoneV : ∀ {k} → (Vec A k → ℕ) → Set
  MonotoneV {zero} f = ⊤
  MonotoneV {suc k} f = (∀ v → Monotone (λ x → f (x ∷ v))) × (∀ x → MonotoneV (λ v → f (x ∷ v)))

  -- Monotone under replacing any one coordinate.
  Coordinatewise : ∀ {k} → (Vec A k → ℕ) → Set
  Coordinatewise f = ∀ i v {x y} → x ⊑ y → f (v [ i ]≔ x) ≤ f (v [ i ]≔ y)

  coordinatewise : ∀ {k} (f : Vec A k → ℕ) → Coordinatewise f → MonotoneV f
  coordinatewise {zero} f c = tt
  coordinatewise {suc k} f c = (λ v {x} x⊑y → c zero (x ∷ v) x⊑y) , (λ x → coordinatewise (λ v → f (x ∷ v)) (λ i v → c (suc i) (x ∷ v)))

  E⃗-mono : ∀ {k} (p : Fin k → A → ℕ) {f g : Vec A k → ℕ} → (∀ v → f v ≤ g v) → E⃗ p f ≤ E⃗ p g
  E⃗-mono {zero} p le = le []
  E⃗-mono {suc k} p le = total-mono (λ x → NP.*-monoʳ-≤ (p zero x) (E⃗-mono (p ∘ suc) (λ v → le (x ∷ v)))) xs

  -- Fubini: an expectation over one more independent state commutes with E⃗.
  E⃗-mix : ∀ {k} (p : Fin k → A → ℕ) (a : A → ℕ) (h : A → Vec A k → ℕ) →
    E⃗ p (λ v → expect xs a (λ x → h x v)) ≡ expect xs a (λ x → E⃗ p (h x))
  E⃗-mix {zero} p a h = refl
  E⃗-mix {suc k} p a h = begin
    total (λ y → p zero y * E⃗ (p ∘ suc) (λ v → expect xs a (λ x → h x (y ∷ v)))) xs
      ≡⟨ total-cong (λ y → cong (p zero y *_) (E⃗-mix (p ∘ suc) a (λ x v → h x (y ∷ v)))) xs ⟩
    total (λ y → p zero y * total (λ x → a x * G y x) xs) xs
      ≡⟨ total-cong (λ y → sym (total-scale (p zero y) (λ x → a x * G y x) xs)) xs ⟩
    total (λ y → total (λ x → p zero y * (a x * G y x)) xs) xs
      ≡⟨ total-swap (λ y x → p zero y * (a x * G y x)) xs xs ⟩
    total (λ x → total (λ y → p zero y * (a x * G y x)) xs) xs
      ≡⟨ total-cong (λ x → trans (total-cong (λ y → Mul.x∙yz≈y∙xz (p zero y) (a x) (G y x)) xs)
                                  (total-scale (a x) (λ y → p zero y * G y x) xs)) xs ⟩
    total (λ x → a x * total (λ y → p zero y * G y x) xs) xs ∎
    where open Relation.Binary.PropositionalEquality.≡-Reasoning
          import Relation.Binary.PropositionalEquality
          G : A → A → ℕ
          G y x = E⃗ (p ∘ suc) (λ v → h x (y ∷ v))

  -- Replacing each coordinate law by a dominating one can only increase
  -- the expectation of a coordinatewise monotone function.
  hybrid : ∀ {k} (p p′ : Fin k → A → ℕ) → (∀ i → Dominated xs (p i) (p′ i)) →
    ∀ f → MonotoneV f → E⃗ p f ≤ E⃗ p′ f
  hybrid {zero} p p′ d f m = NP.≤-refl
  hybrid {suc k} p p′ d f (mono , rest) = begin
    expect xs (p zero) (λ x → E⃗ (p ∘ suc) (λ v → f (x ∷ v)))
      ≤⟨ total-mono (λ x → NP.*-monoʳ-≤ (p zero x) (hybrid (p ∘ suc) (p′ ∘ suc) (d ∘ suc) (λ v → f (x ∷ v)) (rest x))) xs ⟩
    expect xs (p zero) (λ x → E⃗ (p′ ∘ suc) (λ v → f (x ∷ v)))
      ≡⟨ sym (E⃗-mix (p′ ∘ suc) (p zero) (λ x v → f (x ∷ v))) ⟩
    E⃗ (p′ ∘ suc) (λ v → expect xs (p zero) (λ x → f (x ∷ v)))
      ≤⟨ E⃗-mono (p′ ∘ suc) (λ v → dominance xs (d zero) (mono v)) ⟩
    E⃗ (p′ ∘ suc) (λ v → expect xs (p′ zero) (λ x → f (x ∷ v)))
      ≡⟨ E⃗-mix (p′ ∘ suc) (p′ zero) (λ x v → f (x ∷ v)) ⟩
    expect xs (p′ zero) (λ x → E⃗ (p′ ∘ suc) (λ v → f (x ∷ v))) ∎
    where open NP.≤-Reasoning

------------------------------------------------------------------------
-- Total preorders: threshold events suffice.

module Chain (_⊑?_ : ∀ x y → Dec (x ⊑ y)) (⊑-trans : ∀ {x y z} → x ⊑ y → y ⊑ z → x ⊑ z)
             (connex : ∀ x y → x ⊑ y ⊎ y ⊑ x) where

  above : A → A → Bool
  above σ x = does (σ ⊑? x)

  private
    ⊑-refl : ∀ {x} → x ⊑ x
    ⊑-refl {x} with connex x x
    ... | inj₁ le = le
    ... | inj₂ le = le

    above-true : ∀ {σ x} → σ ⊑ x → above σ x ≡ true
    above-true {σ} {x} le with σ ⊑? x
    ... | yes _ = refl
    ... | no ¬le = ⊥-elim (¬le le)

    above-false : ∀ {σ x} → ¬ (σ ⊑ x) → above σ x ≡ false
    above-false {σ} {x} ¬le with σ ⊑? x
    ... | yes le = ⊥-elim (¬le le)
    ... | no _ = refl

    not-true : ∀ {b} → b ≡ false → b ≡ true → ⊥
    not-true refl ()

    -- An event on a list is empty there, or has a least listed element.
    least : ∀ (U : A → Bool) ys →
      All (λ x → U x ≡ false) ys ⊎ Σ A (λ σ → U σ ≡ true × All (λ y → U y ≡ true → σ ⊑ y) ys)
    least U [] = inj₁ []
    least U (y ∷ ys) with U y in eq | least U ys
    ... | false | inj₁ none = inj₁ (eq ∷ none)
    ... | false | inj₂ (σ , u , mins) = inj₂ (σ , u , (λ e → ⊥-elim (not-true eq e)) ∷ mins)
    ... | true | inj₁ none = inj₂ (y , eq , (λ _ → ⊑-refl) ∷ All.map (λ f e → ⊥-elim (not-true f e)) none)
    ... | true | inj₂ (σ , u , mins) with connex y σ
    ...   | inj₁ y⊑σ = inj₂ (y , eq , (λ _ → ⊑-refl) ∷ All.map (λ m e → ⊑-trans y⊑σ (m e)) mins)
    ...   | inj₂ σ⊑y = inj₂ (σ , u , (λ _ → σ⊑y) ∷ mins)

  thresholds : ∀ xs {p p′ : A → ℕ} → (∀ σ → mass xs p (above σ) ≤ mass xs p′ (above σ)) → Dominated xs p p′
  thresholds xs {p} {p′} h U up with least U xs
  ... | inj₁ none = subst (_≤ mass xs p′ U) (sym (trans (total-cong-All xs (All.map (λ e → cong (λ b → if b then p _ else 0) e) none)) (total-zero xs))) z≤n
  ... | inj₂ (σ , u , mins) = subst₂ _≤_ (sym (same p)) (sym (same p′)) (h σ)
    where
    open import Relation.Binary.PropositionalEquality using (subst₂)
    agree : ∀ x → (U x ≡ true → σ ⊑ x) → U x ≡ above σ x
    agree x m with U x in e
    ... | true = sym (above-true (m refl))
    ... | false = sym (above-false (λ le → not-true e (up le u)))
    same : ∀ q → mass xs q U ≡ mass xs q (above σ)
    same q = total-cong-All xs (All.map (λ {x} m → cong (λ b → if b then q x else 0) (agree x m)) mins)
