{-# OPTIONS --safe --without-K #-}
-- Multiplicative transfer of event bounds between finite laws.
--
-- Laws are weight functions on a common list of outcomes, with total
-- weights D (real) and R (reference). If every outcome satisfies
--   real x · R ≤ c · ref x · D            (pointwise domination),
-- then every event E satisfies Pr_real(E) ≤ c · Pr_ref(E), stated without
-- division as Pr real E · R ≤ c · Pr ref E · D (`transfer-mult`). Factors
-- compose: domination by c₁ then c₂ gives c₁c₂ (`compose`). This is the
-- distribution-transfer step of simulation arguments, e.g. the Γ-loss of
-- a first-hit slot search in PQSB (`SimSubset.realProb_le`,
-- pqsb-lean/PQSB/Simulate.lean); `SamplerTransfer` is the special case of
-- sampler laws.
module Probability.Simulation where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Nat.Base using (ℕ; _+_; _*_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (count)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.Finite using (total-mono; total-scaleʳ)

[_] : Bool → ℕ
[ true ] = 1
[ false ] = 0

module _ {X : Set} (xs : List X) where
  Pr : (X → ℕ) → (X → Bool) → ℕ
  Pr w E = total (λ x → w x * [ E x ]) xs

  transfer-mult : ∀ (real ref : X → ℕ) c D R → (∀ x → real x * R ≤ c * ref x * D) →
    ∀ E → Pr real E * R ≤ c * Pr ref E * D
  transfer-mult real ref c D R dom E =
    NP.≤-trans (NP.≤-reflexive (sym (total-scaleʳ R (λ x → real x * [ E x ]) xs)))
    (NP.≤-trans (total-mono point xs)
    (NP.≤-reflexive (trans (total-scaleʳ (c * D) (λ x → ref x * [ E x ]) xs) (re₂ (Pr ref E) c D))))
    where
    re₁ : ∀ r e R → r * e * R ≡ r * R * e
    re₁ = solve-∀
    re₂ : ∀ p c D → p * (c * D) ≡ c * p * D
    re₂ = solve-∀
    re₃ : ∀ c f D e → c * f * D * e ≡ f * e * (c * D)
    re₃ = solve-∀
    point : ∀ x → real x * [ E x ] * R ≤ ref x * [ E x ] * (c * D)
    point x = NP.≤-trans (NP.≤-reflexive (re₁ (real x) [ E x ] R))
      (NP.≤-trans (NP.*-monoˡ-≤ [ E x ] (dom x)) (NP.≤-reflexive (re₃ c (ref x) D [ E x ])))

  -- Mixed bound: domination only on a good set G; the bad set costs its
  -- real probability ε. Pr_real(E) ≤ c·Pr_ref(E) + Pr_real(¬G)
  -- (`transfer-mixed`), stated as
  --   Pr real E · R ≤ c · Pr ref E · D + Pr real (not ∘ G) · R.
  transfer-mixed : ∀ (real ref : X → ℕ) c D R (G : X → Bool) →
    (∀ x → G x ≡ true → real x * R ≤ c * ref x * D) →
    ∀ E → Pr real E * R ≤ c * Pr ref E * D + Pr real (λ x → not (G x)) * R
  transfer-mixed real ref c D R G dom E =
    NP.≤-trans (NP.≤-reflexive (sym (total-scaleʳ R (λ x → real x * [ E x ]) xs)))
    (NP.≤-trans (total-mono (λ x → point x (G x) refl) xs)
    (NP.≤-reflexive (trans (Probability.FixedWeight.total-+ _ _ xs)
      (cong₂ _+_ (trans (total-scaleʳ (c * D) (λ x → ref x * [ E x ]) xs) (re₂ (Pr ref E) c D))
                 (total-scaleʳ R (λ x → real x * [ not (G x) ]) xs)))))
    where
    import Probability.FixedWeight
    open import Relation.Binary.PropositionalEquality using (cong₂)
    re₁ : ∀ r e R → r * e * R ≡ r * R * e
    re₁ = solve-∀
    re₂ : ∀ p c D → p * (c * D) ≡ c * p * D
    re₂ = solve-∀
    re₃ : ∀ c f D e → c * f * D * e ≡ f * e * (c * D)
    re₃ = solve-∀
    bit : ∀ e → [ e ] ≤ 1
    bit true = NP.≤-refl
    bit false = z≤n
    point : ∀ x g → G x ≡ g → real x * [ E x ] * R ≤ ref x * [ E x ] * (c * D) + real x * [ not g ] * R
    point x true e = NP.≤-trans (NP.≤-reflexive (re₁ (real x) [ E x ] R))
      (NP.≤-trans (NP.*-monoˡ-≤ [ E x ] (dom x e)) (NP.≤-trans (NP.≤-reflexive (re₃ c (ref x) D [ E x ])) (NP.m≤m+n _ _)))
    point x false e = NP.≤-trans (NP.*-monoˡ-≤ R (NP.*-monoʳ-≤ (real x) (bit (E x)))) (NP.m≤n+m _ _)

-- Mixed bounds compose. Laws given as masses with a common total (so a
-- probability is mass / total and ε is scaled by the total): if
-- P(E) ≤ C₁·Q(E) + ε₁ and Q(E) ≤ C₂·R(E) + ε₂ for every event, then
-- P(E) ≤ C₁C₂·R(E) + (ε₁ + C₁ε₂) for every event (`compose-mixed`).
compose-mixed : ∀ {Ev : Set} (P Q R : Ev → ℕ) C₁ C₂ ε₁ ε₂ →
  (∀ E → P E ≤ C₁ * Q E + ε₁) → (∀ E → Q E ≤ C₂ * R E + ε₂) →
  ∀ E → P E ≤ C₁ * C₂ * R E + (ε₁ + C₁ * ε₂)
compose-mixed P Q R C₁ C₂ ε₁ ε₂ h₁ h₂ E =
  NP.≤-trans (h₁ E) (NP.≤-trans (NP.+-monoˡ-≤ ε₁ (NP.*-monoʳ-≤ C₁ (h₂ E))) (NP.≤-reflexive (re C₁ C₂ (R E) ε₁ ε₂)))
  where
  re : ∀ a b r e₁ e₂ → a * (b * r + e₂) + e₁ ≡ a * b * r + (e₁ + a * e₂)
  re = solve-∀

-- Domination factors multiply.
compose : ∀ {X : Set} (a b d : X → ℕ) c₁ c₂ A B D →
  (∀ x → a x * B ≤ c₁ * b x * A) → (∀ x → b x * D ≤ c₂ * d x * B) →
  ∀ x → a x * D * B ≤ c₁ * c₂ * d x * A * B
compose a b d c₁ c₂ A B D h₁ h₂ x =
  NP.≤-trans (NP.≤-reflexive (re₁ (a x) D B))
  (NP.≤-trans (NP.*-monoˡ-≤ D (h₁ x))
  (NP.≤-trans (NP.≤-reflexive (re₂ c₁ (b x) A D))
  (NP.≤-trans (NP.*-monoʳ-≤ (c₁ * A) (h₂ x))
  (NP.≤-reflexive (re₃ c₁ c₂ (d x) A B)))))
  where
  re₁ : ∀ a D B → a * D * B ≡ a * B * D
  re₁ = solve-∀
  re₂ : ∀ c b A D → c * b * A * D ≡ c * A * (b * D)
  re₂ = solve-∀
  re₃ : ∀ c₁ c₂ d A B → c₁ * A * (c₂ * d * B) ≡ c₁ * c₂ * d * A * B
  re₃ = solve-∀

-- Real law (3, 1) vs uniform reference (1, 1) on two outcomes, D = 4, R = 2:
-- 3·2 ≤ 3·1·4 and 1·2 ≤ 3·1·4, so every event loses at most a factor 3.
private
  open import Data.Nat.Base using (zero; suc; z≤n; s≤s; _≡ᵇ_)
  open import Data.List.Base using (upTo)
  real ref : ℕ → ℕ
  real zero = 3
  real (suc _) = 1
  ref _ = 1
  dom : ∀ x → real x * 2 ≤ 3 * ref x * 4
  dom zero = NP.≤-trans (NP.n≤1+n 6) (NP.≤-trans (NP.n≤1+n 7) (NP.m≤m+n 8 4))
  dom (suc x) = NP.m≤m+n 2 10
  example : Pr (upTo 2) real (_≡ᵇ 0) * 2 ≤ 3 * Pr (upTo 2) ref (_≡ᵇ 0) * 4
  example = transfer-mult (upTo 2) real ref 3 4 2 dom (_≡ᵇ 0)

-- First-match search over slots with acceptance tests Ps (a list of
-- events on challenges). `first Ps c` is the first slot accepting c.
-- When the tests are pairwise disjoint (`Disjoint`), a successful search
-- is determined by its challenge, so the successful challenges are
-- counted slot by slot (`successes`): #{c : first Ps c ≠ nothing} =
-- Σ_j #{c : Ps_j c}. This is the counting identity behind PQSB
-- `SimOne.card_successful` / `realProb_eq_simProb`.
module FirstMatch {C : Set} where
  open import Data.Maybe.Base using (Maybe; just; nothing; is-just)
  open import Data.Bool.Base using (_∨_; _∧_; if_then_else_)
  open import Data.Nat.Base using (zero; suc)


  first : List (C → Bool) → C → Maybe ℕ
  first [] c = nothing
  first (P ∷ Ps) c = if P c then just 0 else Data.Maybe.Base.map suc (first Ps c)

  any-of : List (C → Bool) → C → Bool
  any-of [] c = false
  any-of (P ∷ Ps) c = P c ∨ any-of Ps c

  data Disjoint : List (C → Bool) → Set where
    []  : Disjoint []
    _∷_ : ∀ {P Ps} → (∀ c → (P c ∧ any-of Ps c) ≡ false) → Disjoint Ps → Disjoint (P ∷ Ps)

  found : ∀ Ps c → is-just (first Ps c) ≡ any-of Ps c
  found [] c = refl
  found (P ∷ Ps) c with P c
  ... | true = refl
  ... | false = trans (map-just (first Ps c)) (found Ps c)
    where
    map-just : ∀ (m : Maybe ℕ) → is-just (Data.Maybe.Base.map suc m) ≡ is-just m
    map-just (just _) = refl
    map-just nothing = refl

  private
    count-∨ : (p q : C → Bool) → (∀ x → (p x ∧ q x) ≡ false) → ∀ xs →
      count (λ x → p x ∨ q x) xs ≡ count p xs + count q xs
    count-∨ p q d [] = refl
    count-∨ p q d (x ∷ xs) with p x | q x | d x
    ... | true | false | _ = cong suc (count-∨ p q d xs)
    ... | false | true | _ = trans (cong suc (count-∨ p q d xs)) (sym (NP.+-suc _ _))
    ... | false | false | _ = count-∨ p q d xs
    ... | true | true | ()

  successes : ∀ Ps → Disjoint Ps → ∀ cs →
    count (λ c → is-just (first Ps c)) cs ≡ total (λ P → count P cs) Ps
  successes Ps d cs = trans (count-cong (found Ps) cs) (go Ps d)
    where
    open import Probability.FixedWeight using (count-cong)
    go : ∀ Ps → Disjoint Ps → count (any-of Ps) cs ≡ total (λ P → count P cs) Ps
    go [] [] = count-none (λ _ → false) (λ _ → refl) cs
      where open import Probability.FixedWeight using (count-none)
    go (P ∷ Ps) (h ∷ d) = trans (count-∨ P (any-of Ps) h cs) (cong (count P cs +_) (go Ps d))

-- Slots "c < 2" and "c = 3" on {0,…,4}: 2 + 1 = 3 successful challenges.
private
  open import Data.Nat.Base using (_<ᵇ_; _≡ᵇ_)
  import Data.Maybe.Base
  open import Data.List.Base using (upTo)
  example-first : count (λ c → Data.Maybe.Base.is-just (FirstMatch.first ((_<ᵇ 2) ∷ (_≡ᵇ 3) ∷ []) c)) (upTo 5) ≡ 3
  example-first = refl

-- Closure of pointwise domination. Maps need no lemma: an event on f(X) is
-- the event E ∘ f on X, so `transfer-mult` applies to it directly.
-- Products: domination by c₁ and c₂ of independent components gives
-- domination by c₁c₂ of the product law, with totals multiplied
-- (`product-domination`). With `transfer-mult` this bounds every event of
-- the pair, including events that couple the components.
product-domination : ∀ {X Y : Set} (real₁ ref₁ : X → ℕ) (real₂ ref₂ : Y → ℕ) c₁ c₂ D₁ D₂ R₁ R₂ →
  (∀ x → real₁ x * R₁ ≤ c₁ * ref₁ x * D₁) → (∀ y → real₂ y * R₂ ≤ c₂ * ref₂ y * D₂) →
  ∀ x y → (real₁ x * real₂ y) * (R₁ * R₂) ≤ (c₁ * c₂) * (ref₁ x * ref₂ y) * (D₁ * D₂)
product-domination real₁ ref₁ real₂ ref₂ c₁ c₂ D₁ D₂ R₁ R₂ d₁ d₂ x y =
  NP.≤-trans (NP.≤-reflexive (re (real₁ x) (real₂ y) R₁ R₂))
    (NP.≤-trans (NP.*-mono-≤ (d₁ x) (d₂ y)) (NP.≤-reflexive (re′ c₁ (ref₁ x) D₁ c₂ (ref₂ y) D₂)))
  where
  re : ∀ a b r s → (a * b) * (r * s) ≡ (a * r) * (b * s)
  re = solve-∀
  re′ : ∀ c f d c′ f′ d′ → (c * f * d) * (c′ * f′ * d′) ≡ (c * c′) * (f * f′) * (d * d′)
  re′ = solve-∀

-- Conditioning on an event F. Restricted to F, the laws have totals
-- Pr real F and Pr ref F. If real is dominated by c and F is not much
-- rarer under real than under ref, Pr ref F · D ≤ c₀ · Pr real F · R, then
-- the conditional laws satisfy domination with factor c·c₀:
--   real x · Pr ref F · (R·D) ≤ c·c₀ · ref x · Pr real F · (R·D)
-- (`condition-domination`); cancel R·D > 0 to apply `transfer-mult` to
-- the conditional laws. Without the lower bound on Pr real F no factor
-- exists: conditioning on an event the real law almost never hits can
-- make it arbitrarily different from the conditioned reference.
module _ {X : Set} (xs : List X) where
  condition-domination : ∀ (real ref : X → ℕ) c c₀ D R (F : X → Bool) →
    (∀ x → real x * R ≤ c * ref x * D) →
    Pr xs ref F * D ≤ c₀ * Pr xs real F * R →
    ∀ x → real x * Pr xs ref F * (R * D) ≤ (c * c₀) * (ref x * Pr xs real F) * (R * D)
  condition-domination real ref c c₀ D R F dom low x =
    NP.≤-trans (NP.≤-reflexive (re (real x) (Pr xs ref F) R D))
      (NP.≤-trans (NP.*-mono-≤ (dom x) low) (NP.≤-reflexive (re′ c (ref x) D c₀ (Pr xs real F) R)))
    where
    re : ∀ a p r d → a * p * (r * d) ≡ (a * r) * (p * d)
    re = solve-∀
    re′ : ∀ c f d c₀ q r → (c * f * d) * (c₀ * q * r) ≡ (c * c₀) * (f * q) * (r * d)
    re′ = solve-∀
