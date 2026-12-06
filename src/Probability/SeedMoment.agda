{-# OPTIONS --safe --without-K #-}
-- The seed-free moment bound (Harel, Mousset and Samotij, "Upper tails via
-- high moments and entropic stability", arXiv:1904.08212v2, Lemma 3.7),
-- for an arbitrary finite law, with absolute thresholds.
--
-- Outcomes ω ∈ Ω carry weights μ(ω) ∈ ℕ (an unnormalized finite law).
-- Edges e carry weights a(e) ∈ ℕ; `inE e ω` says e ⊆ ω, and
--   X(ω) = Σ_e a(e)·[e ⊆ ω].
-- A tuple t = (e₁, …, e_k) stands for the union of its edges; `In t ω`
-- says all of them lie in ω. `Free t` abstracts "the union of t contains
-- no seed", N(ω) "ω contains no seed". Hypotheses:
--   * `shrink`: Free (e ∷ t) ⇒ Free t (a smaller union has fewer seeds);
--   * `sound`: N(ω) and t ⊆ ω ⇒ Free t;
--   * `local`: for Free t of length < L,
--       Σ_e a(e)·μ(t ∪ e ⊆ S) ≤ b·μ(t ⊆ S),
--     i.e. f(U_t) = E[X | U_t ⊆ S] ≤ b (or U_t has zero mass).
-- Then (`seed-free`)
--   T^L · μ(X ≥ T and N) ≤ b^L · μ(Ω).
-- With seeds = sets U, |U| ≤ dL, f(U) ≥ b and every |e| ≤ d, `local` holds
-- because U_t (|U_t| ≤ dL) is not a seed; that gives
-- Pr[X ≥ T, no seed] ≤ (b/T)^L. No independence or monotonicity of f is
-- used. `Levels` allows a factor β(k) per tuple length (sequential moment
-- induction); the conclusion is then Π_{k<L} β(k) in place of b^L.
-- Proof: Z_k = Σ_{|t| = k} a(t)·[Free t]·μ(t ⊆ S) satisfies
-- Z_{k+1} ≤ b·Z_k (`step`), and μ(N·X^L) ≤ Z_L (`moment`).
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
module Probability.SeedMoment {Ω E : Set} (outcomes : List Ω) (edges : List E)
  (μ : Ω → ℕ) (a : E → ℕ) (inE : E → Ω → Bool) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_; _≤_; _<_; _≤ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Bool.Base using (true; false; _∧_; if_then_else_)
import Data.Bool.Base
open import Data.List.Base using ([]; _∷_; map; concatMap; length)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (total; total-cong; total-+)
open import Probability.ListTotals using (total-scale; total-map)
open import Probability.Finite using (total-concatMap; total-mono; total-swap; total-zero)
open import Data.Nat.Tactic.RingSolver using (solve-∀)

bit : Bool → ℕ
bit false = 0
bit true = 1

In : List E → Ω → Bool
In [] ω = true
In (e ∷ t) ω = inE e ω ∧ In t ω

weightT : List E → ℕ
weightT [] = 1
weightT (e ∷ t) = a e * weightT t

tuples : ℕ → List (List E)
tuples zero = [] ∷ []
tuples (suc k) = concatMap (λ e → map (e ∷_) (tuples k)) edges

-- μ(event).
mass : (Ω → ℕ) → ℕ
mass g = total (λ ω → μ ω * g ω) outcomes

X : Ω → ℕ
X ω = total (λ e → a e * bit (inE e ω)) edges

private
  bit-∧ : ∀ x y → bit (x ∧ y) ≡ bit x * bit y
  bit-∧ false y = refl
  bit-∧ true y = sym (N.+-identityʳ (bit y))

  -- Σ over tuples of length k+1 = Σ_e Σ_{t of length k}.
  tuples-suc : ∀ (g : List E → ℕ) k → total g (tuples (suc k)) ≡ total (λ e → total (λ t → g (e ∷ t)) (tuples k)) edges
  tuples-suc g k = trans (total-concatMap g (λ e → map (e ∷_) (tuples k)) edges)
    (total-cong (λ e → total-map g (e ∷_) (tuples k)) edges)

-- X(ω)^k = Σ_{|t| = k} a(t)·[t ⊆ ω].
power : ∀ k ω → X ω ^ k ≡ total (λ t → weightT t * bit (In t ω)) (tuples k)
power zero ω = refl
power (suc k) ω = begin
  X ω * X ω ^ k
    ≡⟨ cong (X ω *_) (power k ω) ⟩
  X ω * P
    ≡⟨ N.*-comm (X ω) P ⟩
  P * X ω
    ≡⟨ sym (total-scale P (λ e → a e * bit (inE e ω)) edges) ⟩
  total (λ e → P * (a e * bit (inE e ω))) edges
    ≡⟨ total-cong (λ e → trans (N.*-comm P _) (sym (total-scale (a e * bit (inE e ω)) _ (tuples k)))) edges ⟩
  total (λ e → total (λ t → a e * bit (inE e ω) * (weightT t * bit (In t ω))) (tuples k)) edges
    ≡⟨ total-cong (λ e → total-cong (λ t → trans (shuffle (a e) (bit (inE e ω)) (weightT t) (bit (In t ω)))
         (cong (a e * weightT t *_) (sym (bit-∧ (inE e ω) (In t ω))))) (tuples k)) edges ⟩
  total (λ e → total (λ t → weightT (e ∷ t) * bit (In (e ∷ t) ω)) (tuples k)) edges
    ≡⟨ sym (tuples-suc (λ t → weightT t * bit (In t ω)) k) ⟩
  total (λ t → weightT t * bit (In t ω)) (tuples (suc k)) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  P = total (λ t → weightT t * bit (In t ω)) (tuples k)
  shuffle : ∀ x y z u → x * y * (z * u) ≡ x * z * (y * u)
  shuffle = solve-∀

-- Finite, division-free Markov inequality restricted to an event.
markov-moment : ∀ (event : Ω → Bool) k T →
  T ^ k * mass (λ ω → bit (event ω ∧ (T ≤ᵇ X ω))) ≤
  mass (λ ω → bit (event ω) * X ω ^ k)
markov-moment event k T = N.≤-trans (N.≤-reflexive (sym (total-scale (T ^ k) _ outcomes)))
  (total-mono point outcomes)
  where
  point : ∀ ω → T ^ k * (μ ω * bit (event ω ∧ (T ≤ᵇ X ω))) ≤ μ ω * (bit (event ω) * X ω ^ k)
  point ω with event ω | T ≤ᵇ X ω in le
  ... | false | _ = N.≤-trans (N.≤-reflexive (trans (cong (T ^ k *_) (N.*-zeroʳ (μ ω)))
      (trans (N.*-zeroʳ (T ^ k)) (sym (N.*-zeroʳ (μ ω)))))) N.≤-refl
  ... | true | false = N.≤-trans (N.≤-reflexive (trans (cong (T ^ k *_) (N.*-zeroʳ (μ ω))) (N.*-zeroʳ (T ^ k)))) z≤n
  ... | true | true = N.≤-trans (N.≤-reflexive (rearrange (T ^ k) (μ ω)))
    (N.*-monoʳ-≤ (μ ω) (N.≤-trans (N.≤-reflexive (N.*-identityʳ (T ^ k)))
      (N.≤-trans (N.^-monoˡ-≤ k (N.≤ᵇ⇒≤ T (X ω) (subst Data.Bool.Base.T (sym le) _)))
        (N.≤-reflexive (sym (N.+-identityʳ (X ω ^ k)))))))
    where
    rearrange : ∀ x m → x * (m * 1) ≡ m * (x * 1)
    rearrange = solve-∀

-- Level-dependent factors: tuples of length k extend with factor β k.
-- On a fixed-weight slice with prefix union of size u ≤ d·k, β k bounds
-- Σ_e a(e)·(w − u)_(|e∖U|)/(n − u)_(|e∖U|) (sequential moment induction,
-- Janson–Ruciński, arXiv:0905.0972, for fixed-weight sampling).
prod : ℕ → (ℕ → ℕ) → ℕ
prod zero β = 1
prod (suc k) β = β k * prod k β

-- Every tuple generated at level k has exactly k entries.
open import Data.List.Relation.Unary.All as TupleAll using (All)
import Data.List.Relation.Unary.All.Properties as TupleAll

tuples-length : ∀ k → All (λ t → length t ≡ k) (tuples k)
tuples-length zero = refl TupleAll.∷ TupleAll.[]
tuples-length (suc k) = go edges
  where
  go : ∀ es → All (λ t → length t ≡ suc k) (concatMap (λ e → map (e ∷_) (tuples k)) es)
  go [] = TupleAll.[]
  go (e ∷ es) = TupleAll.++⁺ (TupleAll.map⁺ (TupleAll.map (cong suc) (tuples-length k))) (go es)

module Levels (Free : List E → Bool) (N : Ω → Bool) (L : ℕ) (β : ℕ → ℕ)
  (shrink : ∀ e t → Free (e ∷ t) ≡ true → Free t ≡ true)
  (sound : ∀ t ω → length t ≤ L → N ω ≡ true → In t ω ≡ true → Free t ≡ true)
  (local : ∀ t → Free t ≡ true → length t < L →
     total (λ e → a e * mass (λ ω → bit (In (e ∷ t) ω))) edges ≤ β (length t) * mass (λ ω → bit (In t ω))) where

  Z : ℕ → ℕ
  Z k = total (λ t → weightT t * bit (Free t) * mass (λ ω → bit (In t ω))) (tuples k)

  private
    open import Data.List.Relation.Unary.All as All using (All; []; _∷_)

    total-mono-All : ∀ {A : Set} {u v : A → ℕ} xs → All (λ x → u x ≤ v x) xs → total u xs ≤ total v xs
    total-mono-All [] [] = z≤n
    total-mono-All (x ∷ xs) (p ∷ ps) = N.+-mono-≤ p (total-mono-All xs ps)

    free-le : ∀ e t → bit (Free (e ∷ t)) ≤ bit (Free t)
    free-le e t with Free (e ∷ t) in fe
    ... | false = z≤n
    ... | true rewrite shrink e t fe = s≤s z≤n

    P : List E → ℕ
    P t = mass (λ ω → bit (In t ω))

    per-tuple : ∀ t → length t < L →
      weightT t * bit (Free t) * total (λ e → a e * P (e ∷ t)) edges ≤ β (length t) * (weightT t * bit (Free t) * P t)
    per-tuple t lt with Free t in ft
    ... | false = N.≤-reflexive (trans (cong (_* total (λ e → a e * P (e ∷ t)) edges) (N.*-zeroʳ (weightT t)))
                   (sym (trans (cong (λ z → β (length t) * (z * P t)) (N.*-zeroʳ (weightT t))) (N.*-zeroʳ (β (length t))))))
    ... | true = N.≤-trans (N.*-monoʳ-≤ (weightT t * 1) (local t ft lt))
                   (N.≤-reflexive (swap (weightT t * 1) (β (length t)) (P t)))
      where
      swap : ∀ x y z → x * (y * z) ≡ y * (x * z)
      swap = solve-∀

  step : ∀ k → k < L → Z (suc k) ≤ β k * Z k
  step k lt = begin
    Z (suc k)
      ≡⟨ tuples-suc (λ t → weightT t * bit (Free t) * P t) k ⟩
    total (λ e → total (λ t → a e * weightT t * bit (Free (e ∷ t)) * P (e ∷ t)) (tuples k)) edges
      ≤⟨ total-mono (λ e → total-mono (λ t → N.*-monoˡ-≤ (P (e ∷ t)) (N.*-monoʳ-≤ (a e * weightT t) (free-le e t))) (tuples k)) edges ⟩
    total (λ e → total (λ t → a e * weightT t * bit (Free t) * P (e ∷ t)) (tuples k)) edges
      ≡⟨ total-swap (λ e t → a e * weightT t * bit (Free t) * P (e ∷ t)) edges (tuples k) ⟩
    total (λ t → total (λ e → a e * weightT t * bit (Free t) * P (e ∷ t)) edges) (tuples k)
      ≡⟨ total-cong (λ t → trans (total-cong (λ e → regroup (a e) (weightT t) (bit (Free t)) (P (e ∷ t))) edges)
           (total-scale (weightT t * bit (Free t)) (λ e → a e * P (e ∷ t)) edges)) (tuples k) ⟩
    total (λ t → weightT t * bit (Free t) * total (λ e → a e * P (e ∷ t)) edges) (tuples k)
      ≤⟨ total-mono-All (tuples k) (All.map (λ {t} len → subst (λ z → _ ≤ β z * _) len (per-tuple t (subst (_< L) (sym len) lt))) (tuples-length k)) ⟩
    total (λ t → β k * (weightT t * bit (Free t) * P t)) (tuples k)
      ≡⟨ total-scale (β k) _ (tuples k) ⟩
    β k * Z k ∎
    where
    open N.≤-Reasoning
    regroup : ∀ x y z u → x * y * z * u ≡ y * z * (x * u)
    regroup = solve-∀

  iterate : ∀ k → k ≤ L → Z k ≤ prod k β * Z 0
  iterate zero _ = N.≤-reflexive (sym (N.+-identityʳ (Z 0)))
  iterate (suc k) le = N.≤-trans (step k le)
    (N.≤-trans (N.*-monoʳ-≤ (β k) (iterate k (N.≤-trans (N.n≤1+n k) le))) (N.≤-reflexive (sym (N.*-assoc (β k) (prod k β) (Z 0)))))

  Z0 : Z 0 ≤ mass (λ _ → 1)
  Z0 with Free []
  ... | false = z≤n
  ... | true = N.≤-reflexive (trans (N.+-identityʳ (mass (λ _ → 1) + 0)) (N.+-identityʳ (mass (λ _ → 1))))

  -- μ(N · X^L) ≤ Z_L.
  moment : mass (λ ω → bit (N ω) * X ω ^ L) ≤ Z L
  moment = begin
    mass (λ ω → bit (N ω) * X ω ^ L)
      ≡⟨ total-cong (λ ω → cong (λ z → μ ω * (bit (N ω) * z)) (power L ω)) outcomes ⟩
    total (λ ω → μ ω * (bit (N ω) * total (λ t → weightT t * bit (In t ω)) (tuples L))) outcomes
      ≡⟨ total-cong (λ ω → trans (cong (μ ω *_) (sym (total-scale (bit (N ω)) _ (tuples L))))
           (sym (total-scale (μ ω) _ (tuples L)))) outcomes ⟩
    total (λ ω → total (λ t → μ ω * (bit (N ω) * (weightT t * bit (In t ω)))) (tuples L)) outcomes
      ≡⟨ total-swap _ outcomes (tuples L) ⟩
    total (λ t → total (λ ω → μ ω * (bit (N ω) * (weightT t * bit (In t ω)))) outcomes) (tuples L)
      ≤⟨ total-mono-All (tuples L) (All.map (λ {t} eq → total-mono (pointwise t (N.≤-reflexive eq)) outcomes) (tuples-length L)) ⟩
    total (λ t → total (λ ω → weightT t * bit (Free t) * (μ ω * bit (In t ω))) outcomes) (tuples L)
      ≡⟨ total-cong (λ t → total-scale (weightT t * bit (Free t)) _ outcomes) (tuples L) ⟩
    Z L ∎
    where
    open N.≤-Reasoning
    pointwise : ∀ t → length t ≤ L → ∀ ω → μ ω * (bit (N ω) * (weightT t * bit (In t ω))) ≤ weightT t * bit (Free t) * (μ ω * bit (In t ω))
    pointwise t le ω with N ω in n | In t ω in i
    ... | false | _ = N.≤-reflexive (trans (cong (μ ω *_) refl) (trans (N.*-zeroʳ (μ ω)) refl)) ⟨ N.≤-trans ⟩ z≤n
      where open import Function.Base using (_⟨_⟩_)
    ... | true | false = N.≤-reflexive (trans (cong (μ ω *_) (trans (N.+-identityʳ _) (N.*-zeroʳ (weightT t)))) (N.*-zeroʳ (μ ω)))
                          ⟨ N.≤-trans ⟩ z≤n
      where open import Function.Base using (_⟨_⟩_)
    ... | true | true rewrite sound t ω le n i = N.≤-reflexive (shape (μ ω) (weightT t))
      where
      shape : ∀ m w → m * (1 * (w * 1)) ≡ w * 1 * (m * 1)
      shape = solve-∀

  -- The final factor needs goodness only for its tail of length L.
  -- This permits excluding bad cores only up to L, even for moment L+1.
  top-moment :
    (top-local : ∀ t → Free t ≡ true → length t ≡ L →
       total (λ e → a e * P (e ∷ t)) edges ≤ β L * P t) →
    mass (λ ω → bit (N ω) * X ω ^ suc L) ≤ β L * Z L
  top-moment top-local = begin
    mass (λ ω → bit (N ω) * X ω ^ suc L)
      ≡⟨ total-cong (λ ω → cong (λ z → μ ω * (bit (N ω) * z)) (power (suc L) ω)) outcomes ⟩
    total (λ ω → μ ω * (bit (N ω) * total (λ t → weightT t * bit (In t ω)) (tuples (suc L)))) outcomes
      ≡⟨ total-cong (λ ω → cong (λ z → μ ω * (bit (N ω) * z)) (tuples-suc (λ t → weightT t * bit (In t ω)) L)) outcomes ⟩
    total (λ ω → μ ω * (bit (N ω) * total (λ e → total (λ t → weightT (e ∷ t) * bit (In (e ∷ t) ω)) (tuples L)) edges)) outcomes
      ≡⟨ total-cong (λ ω → trans (cong (μ ω *_) (sym (total-scale (bit (N ω)) _ edges))) (sym (total-scale (μ ω) _ edges))) outcomes ⟩
    total (λ ω → total (λ e → μ ω * (bit (N ω) * total (λ t → weightT (e ∷ t) * bit (In (e ∷ t) ω)) (tuples L))) edges) outcomes
      ≡⟨ total-swap _ outcomes edges ⟩
    total (λ e → total (λ ω → μ ω * (bit (N ω) * total (λ t → weightT (e ∷ t) * bit (In (e ∷ t) ω)) (tuples L))) outcomes) edges
      ≡⟨ total-cong (λ e → trans (total-cong (λ ω → trans (cong (μ ω *_) (sym (total-scale (bit (N ω)) _ (tuples L)))) (sym (total-scale (μ ω) _ (tuples L)))) outcomes) (total-swap _ outcomes (tuples L))) edges ⟩
    total (λ e → total (λ t → total (λ ω → μ ω * (bit (N ω) * (weightT (e ∷ t) * bit (In (e ∷ t) ω)))) outcomes) (tuples L)) edges
      ≤⟨ total-mono (λ e → total-mono-All (tuples L) (All.map (λ {t} eq → total-mono (point e t (N.≤-reflexive eq)) outcomes) (tuples-length L))) edges ⟩
    total (λ e → total (λ t → total (λ ω → a e * weightT t * bit (Free t) * (μ ω * bit (In (e ∷ t) ω))) outcomes) (tuples L)) edges
      ≡⟨ total-cong (λ e → total-cong (λ t → total-scale (a e * weightT t * bit (Free t)) _ outcomes) (tuples L)) edges ⟩
    total (λ e → total (λ t → a e * weightT t * bit (Free t) * P (e ∷ t)) (tuples L)) edges
      ≡⟨ total-swap _ edges (tuples L) ⟩
    total (λ t → total (λ e → a e * weightT t * bit (Free t) * P (e ∷ t)) edges) (tuples L)
      ≡⟨ total-cong (λ t → trans (total-cong (λ e → regroup (a e) (weightT t) (bit (Free t)) (P (e ∷ t))) edges) (total-scale (weightT t * bit (Free t)) _ edges)) (tuples L) ⟩
    total (λ t → weightT t * bit (Free t) * total (λ e → a e * P (e ∷ t)) edges) (tuples L)
      ≤⟨ total-mono-All (tuples L) (All.map (λ {t} eq → per-top t eq) (tuples-length L)) ⟩
    total (λ t → β L * (weightT t * bit (Free t) * P t)) (tuples L)
      ≡⟨ total-scale (β L) _ (tuples L) ⟩
    β L * Z L ∎
    where
    open N.≤-Reasoning
    regroup : ∀ x y z u → x * y * z * u ≡ y * z * (x * u)
    regroup = solve-∀
    point : ∀ e t → length t ≤ L → ∀ ω →
      μ ω * (bit (N ω) * (weightT (e ∷ t) * bit (In (e ∷ t) ω))) ≤
      a e * weightT t * bit (Free t) * (μ ω * bit (In (e ∷ t) ω))
    point e t size ω with N ω in no | inE e ω in he | In t ω in ta
    ... | false | _ | _ = N.≤-trans (N.≤-reflexive (N.*-zeroʳ (μ ω))) z≤n
    ... | true | false | _ = N.≤-trans (N.≤-reflexive (trans (cong (μ ω *_) (trans (N.+-identityʳ _) (N.*-zeroʳ (a e * weightT t)))) (N.*-zeroʳ (μ ω)))) z≤n
    ... | true | true | false = N.≤-trans (N.≤-reflexive (trans (cong (μ ω *_) (trans (N.+-identityʳ _) (N.*-zeroʳ (a e * weightT t)))) (N.*-zeroʳ (μ ω)))) z≤n
    ... | true | true | true rewrite sound t ω size no ta = N.≤-reflexive (shape (μ ω) (a e) (weightT t))
      where
      shape : ∀ m x w → m * (1 * (x * w * 1)) ≡ x * w * 1 * (m * 1)
      shape = solve-∀
    per-top : ∀ t → length t ≡ L →
      weightT t * bit (Free t) * total (λ e → a e * P (e ∷ t)) edges ≤ β L * (weightT t * bit (Free t) * P t)
    per-top t eq with Free t in ft
    ... | false = N.≤-reflexive (trans (cong (_* total (λ e → a e * P (e ∷ t)) edges) (N.*-zeroʳ (weightT t)))
      (sym (trans (cong (λ z → β L * (z * P t)) (N.*-zeroʳ (weightT t))) (N.*-zeroʳ (β L)))))
    ... | true = N.≤-trans (N.*-monoʳ-≤ (weightT t * 1) (top-local t ft eq)) (N.≤-reflexive (rearrange (weightT t * 1) (β L) (P t)))
      where
      rearrange : ∀ x y z → x * (y * z) ≡ y * (x * z)
      rearrange = solve-∀

  -- Markov: T^L · μ(N and X ≥ T) ≤ b^L · μ(Ω).
  seed-free : ∀ T → T ^ L * mass (λ ω → bit (N ω ∧ (T ≤ᵇ X ω))) ≤ prod L β * mass (λ _ → 1)
  seed-free T = N.≤-trans (markov-moment N L T)
    (N.≤-trans moment (N.≤-trans (iterate L N.≤-refl)
      (N.*-monoʳ-≤ (prod L β) Z0)))

-- Constant factor b: the seed-free bound T^L·μ(X ≥ T, no seed) ≤ b^L·μ(Ω).
module Bound (Free : List E → Bool) (N : Ω → Bool) (L b : ℕ)
  (shrink : ∀ e t → Free (e ∷ t) ≡ true → Free t ≡ true)
  (sound : ∀ t ω → length t ≤ L → N ω ≡ true → In t ω ≡ true → Free t ≡ true)
  (local : ∀ t → Free t ≡ true → length t < L →
     total (λ e → a e * mass (λ ω → bit (In (e ∷ t) ω))) edges ≤ b * mass (λ ω → bit (In t ω))) where

  open Levels Free N L (λ _ → b) shrink sound local public using (Z; step; moment)

  private
    prod-const : ∀ k → prod k (λ _ → b) ≡ b ^ k
    prod-const zero = refl
    prod-const (suc k) = cong (b *_) (prod-const k)

  seed-free : ∀ T → T ^ L * mass (λ ω → bit (N ω ∧ (T ≤ᵇ X ω))) ≤ b ^ L * mass (λ _ → 1)
  seed-free T = subst (λ z → _ ≤ z * mass (λ _ → 1)) (prod-const L) (Levels.seed-free Free N L (λ _ → b) shrink sound local T)

-- The restricted moment part of conditional-moment peeling. The explicit
-- Free and N hypotheses encode good prefixes and the absence of bad cores.
-- This follows the finite core of Lemmas 3.7–3.8 of
-- https://arxiv.org/abs/1904.08212.
module ConditionalMoment (Free : List E → Bool) (N : Ω → Bool) (L b : ℕ)
  (shrink : ∀ e t → Free (e ∷ t) ≡ true → Free t ≡ true)
  (sound : ∀ t ω → length t ≤ L → N ω ≡ true → In t ω ≡ true → Free t ≡ true)
  (local : ∀ t → Free t ≡ true → length t < L →
     total (λ e → a e * mass (λ ω → bit (In (e ∷ t) ω))) edges ≤ b * mass (λ ω → bit (In t ω))) where

  private
    module Lvl = Levels Free N L (λ _ → b) shrink sound local

    constant-product : ∀ k → prod k (λ _ → b) ≡ b ^ k
    constant-product zero = refl
    constant-product (suc k) = cong (b *_) (constant-product k)

  restricted-moment : mass (λ ω → bit (N ω) * X ω ^ L) ≤ b ^ L * mass (λ _ → 1)
  restricted-moment = N.≤-trans Lvl.moment
    (N.≤-trans (Lvl.iterate L N.≤-refl)
      (N.≤-trans (N.*-monoʳ-≤ (prod L (λ _ → b)) Lvl.Z0)
        (N.≤-reflexive (cong (_* mass (λ _ → 1)) (constant-product L)))))

  threshold = Bound.seed-free Free N L b shrink sound local

-- A core is good exactly when its unnormalized conditional first moment
-- is at most b times its mass. This makes zero-mass cores harmless.
good-core : ℕ → List E → Bool
good-core b t = total (λ e → a e * mass (λ ω → bit (In (e ∷ t) ω))) edges ≤ᵇ
  b * mass (λ ω → bit (In t ω))

-- Core goodness depends only on the event represented by the tuple.
-- Thus two tuples whose edge unions have the same containment event
-- have identical conditional first-moment tests, even with repetitions.
good-core-cong : ∀ b t u → (∀ ω → In t ω ≡ In u ω) → good-core b t ≡ good-core b u
good-core-cong b t u same = cong₂ _≤ᵇ_
  (total-cong (λ e → cong (a e *_) (total-cong
    (λ ω → cong (μ ω *_) (cong bit (cong (inE e ω ∧_) (same ω)))) outcomes)) edges)
  (cong (b *_) (total-cong (λ ω → cong (μ ω *_) (cong bit (same ω))) outcomes))

-- Repeating an edge does not change the event represented by a core.
good-core-repeat : ∀ b e t → good-core b (e ∷ e ∷ t) ≡ good-core b (e ∷ t)
good-core-repeat b e t = good-core-cong b (e ∷ e ∷ t) (e ∷ t) same
  where
  same : ∀ ω → In (e ∷ e ∷ t) ω ≡ In (e ∷ t) ω
  same ω with inE e ω
  ... | false = refl
  ... | true = refl

-- The order of two adjacent edges does not affect the core test.
good-core-swap : ∀ b e f t → good-core b (e ∷ f ∷ t) ≡ good-core b (f ∷ e ∷ t)
good-core-swap b e f t = good-core-cong b (e ∷ f ∷ t) (f ∷ e ∷ t) same
  where
  same : ∀ ω → In (e ∷ f ∷ t) ω ≡ In (f ∷ e ∷ t) ω
  same ω with inE e ω | inE f ω
  ... | false | false = refl
  ... | false | true = refl
  ... | true | false = refl
  ... | true | true = refl

-- Goodness of every suffix gives a hereditary condition for tuple peeling.
good-suffixes : ℕ → List E → Bool
good-suffixes b [] = good-core b []
good-suffixes b (e ∷ t) = good-core b (e ∷ t) ∧ good-suffixes b t

private
  suffix-shrink : ∀ b e t → good-suffixes b (e ∷ t) ≡ true → good-suffixes b t ≡ true
  suffix-shrink b e t eq with good-core b (e ∷ t) | good-suffixes b t
  ... | true | true = refl

  local-good : ∀ b t → good-suffixes b t ≡ true →
    total (λ e → a e * mass (λ ω → bit (In (e ∷ t) ω))) edges ≤ b * mass (λ ω → bit (In t ω))
  local-good b [] eq = N.≤ᵇ⇒≤ _ _ (subst Data.Bool.Base.T (sym eq) _)
  local-good b (e ∷ t) eq with good-core b (e ∷ t) in h | good-suffixes b t
  ... | true | true = N.≤ᵇ⇒≤ _ _ (subst Data.Bool.Base.T (sym h) _)

-- The only remaining event-specific premise says that every occurring
-- tuple of length at most L has no bad suffix on the selected outcomes.
module GoodCoreBound (Nevent : Ω → Bool) (L b : ℕ)
  (sound : ∀ t ω → length t ≤ L → Nevent ω ≡ true → In t ω ≡ true → good-suffixes b t ≡ true) where

  private
    module C = ConditionalMoment (good-suffixes b) Nevent L b (suffix-shrink b) sound
      (λ t good _ → local-good b t good)

  moment = C.restricted-moment
  threshold = C.threshold

-- A finite family of occurring bad cores. Requiring every edge to be
-- listed ensures every tuple considered by the moment expansion is listed.
import Data.List.Membership.Propositional
import Data.Sum.Base
import Data.Empty
import Relation.Nullary
module EnumeratedCores (listed : ∀ e → e Data.List.Membership.Propositional.∈ edges) (L b : ℕ) where
  open import Data.List.Base using (_++_)
  open import Data.Bool.Base using (not; _∨_)
  import Data.Bool.Properties as B
  open import Data.Bool.ListAction using (any)
  open import Data.List.Membership.Propositional using (_∈_; lose)
  open import Data.List.Membership.Propositional.Properties using (∈-map⁺; ∈-concatMap⁺; ∈-++⁺ˡ; ∈-++⁺ʳ)
  open import Data.List.Relation.Unary.Any using (here)
  import Data.List.Relation.Unary.Any.Properties as Any
  import Data.List.Relation.Unary.Any as AnyList
  import Data.List.Membership.Propositional.Properties as Membership
  open import Data.Product.Base using (Σ; _×_; _,_)
  open import Data.Unit.Base using (tt)

  cores : ℕ → List (List E)
  cores zero = tuples zero
  cores (suc k) = tuples (suc k) ++ cores k

  -- Each listed core uses at most L edges.
  cores-length : ∀ k → All (λ t → length t ≤ k) (cores k)
  cores-length zero = TupleAll.map (λ eq → N.≤-reflexive eq) (tuples-length zero)
  cores-length (suc k) = TupleAll.++⁺
    (TupleAll.map (λ eq → N.≤-reflexive eq) (tuples-length (suc k)))
    (TupleAll.map N.m≤n⇒m≤1+n (cores-length k))

  private
    tuple-listed : ∀ t → t ∈ tuples (length t)
    tuple-listed [] = here refl
    tuple-listed (e ∷ t) = ∈-concatMap⁺ (λ q → map (q ∷_) (tuples (length t))) (lose (listed e) (∈-map⁺ (e ∷_) (tuple-listed t)))

    covered : ∀ t k → length t ≤ k → t ∈ cores k
    covered [] zero le = here refl
    covered t (suc k) le with N.m≤n⇒m<n∨m≡n le
    ... | Data.Sum.Base.inj₁ lt = ∈-++⁺ʳ _ (covered t k (N.≤-pred lt))
    ... | Data.Sum.Base.inj₂ eq = ∈-++⁺ˡ (subst (t ∈_) (cong tuples eq) (tuple-listed t))

  bad : List E → Ω → Bool
  bad t ω = not (good-core b t) ∧ In t ω

  safe : Ω → Bool
  safe ω = not (any (λ t → bad t ω) (cores L))

  private
    contradiction : ∀ {b} → Data.Bool.Base.T b → not b ≡ true → Data.Empty.⊥
    contradiction {true} _ ()
    contradiction {false} () _

    bad-absent : ∀ t ω → length t ≤ L → safe ω ≡ true → In t ω ≡ true → good-core b t ≡ true
    bad-absent t ω size safeω inω with good-core b t in good
    ... | true = refl
    ... | false = Data.Empty.⊥-elim (contradiction
      (Any.any⁺ (λ q → bad q ω) (lose (covered t L size) (subst Data.Bool.Base.T (sym (trans (cong (λ z → not z ∧ In t ω) good) inω)) tt))) safeω)

    suffix-sound : ∀ t ω → length t ≤ L → safe ω ≡ true → In t ω ≡ true → good-suffixes b t ≡ true
    suffix-sound [] ω size ok hit = bad-absent [] ω size ok hit
    suffix-sound (e ∷ t) ω size ok hit with inE e ω in head-hit | In t ω in tail-hit
    ... | true | true = cong₂ _∧_ (bad-absent (e ∷ t) ω size ok (trans (cong₂ _∧_ head-hit tail-hit) refl))
      (suffix-sound t ω (N.≤-trans (N.n≤1+n (length t)) size) ok tail-hit)
    ... | false | _ with () ← hit
    ... | true | false with () ← hit

  module Result = GoodCoreBound safe L b suffix-sound

  -- For moment L+1 it suffices to exclude bad cores of length at most L.
  private
    module Short = Levels (good-suffixes b) safe L (λ _ → b) (suffix-shrink b) suffix-sound
      (λ t good _ → local-good b t good)

    const-prod : ∀ k → prod k (λ _ → b) ≡ b ^ k
    const-prod zero = refl
    const-prod (suc k) = cong (b *_) (const-prod k)

  short-moment : mass (λ ω → bit (safe ω) * X ω ^ suc L) ≤ b ^ suc L * mass (λ _ → 1)
  short-moment = N.≤-trans (Short.top-moment (λ t good _ → local-good b t good))
    (N.≤-trans (N.*-monoʳ-≤ b (Short.iterate L N.≤-refl))
      (N.≤-trans (N.*-monoʳ-≤ b (N.*-monoʳ-≤ (prod L (λ _ → b)) Short.Z0))
        (N.≤-reflexive (trans (sym (N.*-assoc b (prod L (λ _ → b)) (mass (λ _ → 1))))
          (cong (λ z → b * z * mass (λ _ → 1)) (const-prod L))))))

  short-threshold : ∀ T → T ^ suc L * mass (λ ω → bit (safe ω ∧ (T ≤ᵇ X ω))) ≤ b ^ suc L * mass (λ _ → 1)
  short-threshold T = N.≤-trans (markov-moment safe (suc L) T) short-moment

  -- Split the upper-tail event into bad-core and safe outcomes. This
  -- needs no independence and retains the common unnormalized mass.
  tail-split : ∀ T → mass (λ ω → bit (T ≤ᵇ X ω)) ≤
    mass (λ ω → bit (not (safe ω))) + mass (λ ω → bit (safe ω ∧ (T ≤ᵇ X ω)))
  tail-split T = N.≤-trans (total-mono point outcomes)
    (N.≤-reflexive (total-+ (λ ω → μ ω * bit (not (safe ω)))
      (λ ω → μ ω * bit (safe ω ∧ (T ≤ᵇ X ω))) outcomes))
    where
    point : ∀ ω → μ ω * bit (T ≤ᵇ X ω) ≤
      μ ω * bit (not (safe ω)) + μ ω * bit (safe ω ∧ (T ≤ᵇ X ω))
    point ω with safe ω | T ≤ᵇ X ω
    ... | false | false = N.≤-trans (N.≤-reflexive (N.*-zeroʳ (μ ω))) z≤n
    ... | false | true = N.m≤m+n (μ ω * 1) (μ ω * 0)
    ... | true | false = N.≤-trans (N.≤-reflexive (N.*-zeroʳ (μ ω))) z≤n
    ... | true | true = N.≤-reflexive (sym (trans (cong (_+ (μ ω * 1)) (N.*-zeroʳ (μ ω))) (N.+-identityˡ (μ ω * 1))))

  -- Division-free upper-tail bound, valid for arbitrary finite weights.
  tail-bound : ∀ T → T ^ L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
    T ^ L * mass (λ ω → bit (not (safe ω))) + b ^ L * mass (λ _ → 1)
  tail-bound T = N.≤-trans (N.*-monoʳ-≤ (T ^ L) (tail-split T))
    (N.≤-trans (N.≤-reflexive (N.*-distribˡ-+ (T ^ L) _ _))
      (N.+-monoʳ-≤ (T ^ L * mass (λ ω → bit (not (safe ω)))) (Result.threshold T)))

  -- A finite union is at most the sum of its event masses, even when
  -- the listed cores repeat or their events overlap.
  mass-any-bound : ∀ ts → mass (λ ω → bit (any (λ t → bad t ω) ts)) ≤
    total (λ t → mass (λ ω → bit (bad t ω))) ts
  mass-any-bound ts = N.≤-trans
    (total-mono (λ ω → N.*-monoʳ-≤ (μ ω) (point ts ω)) outcomes)
    (N.≤-trans (N.≤-reflexive (total-cong (λ ω → sym (total-scale (μ ω) (λ t → bit (bad t ω)) ts)) outcomes))
      (N.≤-reflexive (total-swap (λ ω t → μ ω * bit (bad t ω)) outcomes ts)))
    where
    point : ∀ ts ω → bit (any (λ t → bad t ω) ts) ≤ total (λ t → bit (bad t ω)) ts
    point [] ω = z≤n
    point (t ∷ ts) ω with bad t ω
    ... | true = s≤s z≤n
    ... | false = point ts ω

  -- Equal containment events yield equal bad-core events.
  bad-cong : ∀ t u → (∀ ω → In t ω ≡ In u ω) → ∀ ω → bad t ω ≡ bad u ω
  bad-cong t u same ω = cong₂ _∧_ (cong not (good-core-cong b t u same)) (same ω)

  -- A representative for each tuple gives a covering family automatically.
  event-cover : ∀ reps →
    (∀ t → t ∈ cores L → Σ (List E) (λ u → (u ∈ reps) × (∀ ω → In t ω ≡ In u ω))) →
    ∀ ω → any (λ t → bad t ω) (cores L) ≡ true → any (λ t → bad t ω) reps ≡ true
  event-cover reps choose ω hit = consume t member (Any.lookup-result hit-any)
    where
    hit-any = Any.any⁻ (λ z → bad z ω) (cores L) (subst Data.Bool.Base.T (sym hit) tt)
    t = AnyList.lookup hit-any
    member = Membership.∈-lookup (AnyList.index hit-any)
    truth : ∀ {v} → Data.Bool.Base.T v → v ≡ true
    truth {true} _ = refl
    truth {false} ()
    consume : ∀ t → t ∈ cores L → Data.Bool.Base.T (bad t ω) → any (λ z → bad z ω) reps ≡ true
    consume t member hit-t with choose t member
    ... | u , member-u , same = truth (Any.any⁺ (λ z → bad z ω)
      (lose member-u (subst Data.Bool.Base.T (bad-cong t u same ω) hit-t)))

  -- If equivalence of containment events is decidable, retain one tuple
  -- for each event using the standard list deduplication algorithm.
  module DeduplicatedBy
    (_≈_ : List E → List E → Set)
    (equiv? : (t u : List E) → Relation.Nullary.Dec (t ≈ u))
    (sound : ∀ t u → t ≈ u → ∀ ω → In t ω ≡ In u ω) where
    open import Data.List.Base using (deduplicate)
    import Data.List.Properties as ListProperties

    representatives : List (List E)
    representatives = deduplicate equiv? (cores L)

    select : ∀ t → t ∈ cores L →
      Σ (List E) (λ u → (u ∈ representatives) × (∀ ω → In t ω ≡ In u ω))
    select t member = AnyList.lookup witness , Membership.∈-lookup (AnyList.index witness) , Any.lookup-result witness
      where
      witness = Any.deduplicate⁺ equiv? (λ {x} {y} eq original ω → trans (original ω) (sym (sound y x eq ω)))
        (lose member (λ ω → refl))

    no-longer : length representatives ≤ length (cores L)
    no-longer = ListProperties.length-deduplicate equiv? (cores L)

  module Deduplicated
    (equiv? : (t u : List E) → Relation.Nullary.Dec (∀ ω → In t ω ≡ In u ω)) =
    DeduplicatedBy (λ t u → ∀ ω → In t ω ≡ In u ω) equiv? (λ t u eq → eq)

  -- Representatives need only cover the union of bad-core events.
  representative-bound : ∀ reps →
    (∀ ω → any (λ t → bad t ω) (cores L) ≡ true → any (λ t → bad t ω) reps ≡ true) →
    mass (λ ω → bit (not (safe ω))) ≤ total (λ t → mass (λ ω → bit (bad t ω))) reps
  representative-bound reps cover = N.≤-trans
    (N.≤-reflexive (total-cong (λ ω → cong (λ z → μ ω * bit z) (B.not-involutive (any (λ t → bad t ω) (cores L)))) outcomes))
    (N.≤-trans (total-mono (λ ω → N.*-monoʳ-≤ (μ ω) (point ω)) outcomes) (mass-any-bound reps))
    where
    point : ∀ ω → bit (any (λ t → bad t ω) (cores L)) ≤ bit (any (λ t → bad t ω) reps)
    point ω with any (λ t → bad t ω) (cores L) in original | any (λ t → bad t ω) reps in representative
    ... | false | false = z≤n
    ... | false | true = z≤n
    ... | true | true = N.≤-refl
    ... | true | false with () ← trans (sym representative) (cover ω original)

  bad-union-bound : mass (λ ω → bit (not (safe ω))) ≤
    total (λ t → mass (λ ω → bit (bad t ω))) (cores L)
  bad-union-bound = representative-bound (cores L) (λ ω hit → hit)

  representative-tail-bound : ∀ reps →
    (∀ ω → any (λ t → bad t ω) (cores L) ≡ true → any (λ t → bad t ω) reps ≡ true) →
    ∀ T → T ^ L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
      T ^ L * total (λ t → mass (λ ω → bit (bad t ω))) reps + b ^ L * mass (λ _ → 1)
  representative-tail-bound reps cover T = N.≤-trans (tail-bound T)
    (N.+-monoˡ-≤ (b ^ L * mass (λ _ → 1)) (N.*-monoʳ-≤ (T ^ L) (representative-bound reps cover)))

  -- Moment L+1 still needs representatives only through level L.
  short-representative-tail-bound : ∀ reps →
    (∀ ω → any (λ t → bad t ω) (cores L) ≡ true → any (λ t → bad t ω) reps ≡ true) →
    ∀ T → T ^ suc L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
      T ^ suc L * total (λ t → mass (λ ω → bit (bad t ω))) reps + b ^ suc L * mass (λ _ → 1)
  short-representative-tail-bound reps cover T = N.≤-trans (N.*-monoʳ-≤ (T ^ suc L) (tail-split T))
    (N.≤-trans (N.≤-reflexive (N.*-distribˡ-+ (T ^ suc L) _ _))
      (N.+-mono-≤ (N.*-monoʳ-≤ (T ^ suc L) (representative-bound reps cover)) (short-threshold T)))

  support-representative-tail-bound : ∀ reps →
    (∀ t → t ∈ cores L → Σ (List E) (λ u → (u ∈ reps) × (∀ ω → In t ω ≡ In u ω))) →
    ∀ T → T ^ L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
      T ^ L * total (λ t → mass (λ ω → bit (bad t ω))) reps + b ^ L * mass (λ _ → 1)
  support-representative-tail-bound reps choose = representative-tail-bound reps (event-cover reps choose)

  deduplicated-by-tail-bound :
    (_≈_ : List E → List E → Set) →
    (equiv? : (t u : List E) → Relation.Nullary.Dec (t ≈ u)) →
    (sound : ∀ t u → t ≈ u → ∀ ω → In t ω ≡ In u ω) →
    let reps = DeduplicatedBy.representatives _≈_ equiv? sound in
    ∀ T → T ^ L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
      T ^ L * total (λ t → mass (λ ω → bit (bad t ω))) reps + b ^ L * mass (λ _ → 1)
  deduplicated-by-tail-bound _≈_ equiv? sound = support-representative-tail-bound
    (DeduplicatedBy.representatives _≈_ equiv? sound) (DeduplicatedBy.select _≈_ equiv? sound)

  deduplicated-tail-bound :
    (equiv? : (t u : List E) → Relation.Nullary.Dec (∀ ω → In t ω ≡ In u ω)) →
    let reps = Deduplicated.representatives equiv? in
    ∀ T → T ^ L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
      T ^ L * total (λ t → mass (λ ω → bit (bad t ω))) reps + b ^ L * mass (λ _ → 1)
  deduplicated-tail-bound equiv? = deduplicated-by-tail-bound
    (λ t u → ∀ ω → In t ω ≡ In u ω) equiv? (λ t u eq → eq)

  explicit-tail-bound : ∀ T → T ^ L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
    T ^ L * total (λ t → mass (λ ω → bit (bad t ω))) (cores L) + b ^ L * mass (λ _ → 1)
  explicit-tail-bound T = N.≤-trans (tail-bound T)
    (N.+-monoˡ-≤ (b ^ L * mass (λ _ → 1)) (N.*-monoʳ-≤ (T ^ L) bad-union-bound))

  -- A moment of order L+1 needs only bad cores of length at most L.
  short-explicit-tail-bound : ∀ T → T ^ suc L * mass (λ ω → bit (T ≤ᵇ X ω)) ≤
    T ^ suc L * total (λ t → mass (λ ω → bit (bad t ω))) (cores L) + b ^ suc L * mass (λ _ → 1)
  short-explicit-tail-bound T = N.≤-trans (N.*-monoʳ-≤ (T ^ suc L) (tail-split T))
    (N.≤-trans (N.≤-reflexive (N.*-distribˡ-+ (T ^ suc L) _ _))
      (N.+-mono-≤ (N.*-monoʳ-≤ (T ^ suc L) bad-union-bound) (short-threshold T)))
