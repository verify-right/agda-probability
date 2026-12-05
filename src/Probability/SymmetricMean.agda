{-# OPTIONS --safe --without-K #-}
-- The elementary symmetric mean is at most the power of the arithmetic mean:
--   e_k(x₁, …, x_m)/C(m, k) ≤ ((x₁ + ⋯ + x_m)/m)^k     (xᵢ ≥ 0),
-- stated without division as m^k·e_k(x) ≤ C(m, k)·(Σx)^k (`esymm-le`).
-- For sampling k of m values without replacement, the left side is the
-- mean of the product of the sample, the right side the k-th power of the
-- population mean: a product-moment comparison with independent draws.
--
-- Direct port of `Sample.esymm_le` and `Sample.tangent_le`
-- (anthropics-formal-math, eth/proof/rates/ClauseBound/Group/Sample.lean),
-- moved from ℝ to ℕ by scaling the two means by m(m + 1):
-- U = (m + 1)·T, W = m·(y + T) for the new value y and old total T.
-- Induction on the population uses the recurrence of
-- `FactorialMoments.elementary`, Pascal's rule and `SliceMoments.absorb`.
-- It is the S_k ≤ S_1^k case of Maclaurin's inequality (Hardy, Littlewood
-- and Pólya, *Inequalities*, 2nd ed., Thm. 52); Newton's inequalities are
-- not used.
module Probability.SymmetricMean where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
open import Data.List.Base using ([]; _∷_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (_,_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FactorialMoments NP.+-*-commutativeSemiring using (elementary)
open import Probability.FixedWeight using (choose)
open import Probability.SliceMoments using (absorb)

private
  -- b ≤ a ⇒ aᵖb + bᵖa ≤ aᵖ⁺¹ + bᵖ⁺¹, i.e. (aᵖ − bᵖ)(a − b) ≥ 0.
  rearrange-≤ : ∀ p b d → (b + d) ^ p * b + b ^ p * (b + d) ≤ (b + d) ^ p * (b + d) + b ^ p * b
  rearrange-≤ p b d = begin
    (b + d) ^ p * b + b ^ p * (b + d)        ≡⟨ e₁ ((b + d) ^ p) (b ^ p) b d ⟩
    (b + d) ^ p * b + b ^ p * b + b ^ p * d  ≤⟨ NP.+-monoʳ-≤ ((b + d) ^ p * b + b ^ p * b) (NP.*-monoˡ-≤ d (NP.^-monoˡ-≤ p (NP.m≤m+n b d))) ⟩
    (b + d) ^ p * b + b ^ p * b + (b + d) ^ p * d ≡⟨ e₂ ((b + d) ^ p) (b ^ p) b d ⟩
    (b + d) ^ p * (b + d) + b ^ p * b ∎
    where
    open NP.≤-Reasoning
    e₁ : ∀ A B b d → A * b + B * (b + d) ≡ A * b + B * b + B * d
    e₁ = solve-∀
    e₂ : ∀ A B b d → A * b + B * b + A * d ≡ A * (b + d) + B * b
    e₂ = solve-∀

  ordered : ∀ p b a → b ≤ a → a ^ p * b + b ^ p * a ≤ a ^ p * a + b ^ p * b
  ordered p b a le with NP.m≤n⇒∃[o]m+o≡n le
  ... | d , refl = rearrange-≤ p b d

  rearrange : ∀ p u w → w ^ p * u + u ^ p * w ≤ w ^ suc p + u ^ suc p
  rearrange p u w with NP.≤-total u w
  ... | inj₁ u≤w = NP.≤-trans (ordered p u w u≤w) (NP.≤-reflexive (cong₂ _+_ (NP.*-comm (w ^ p) w) (NP.*-comm (u ^ p) u)))
  ... | inj₂ w≤u = NP.≤-trans (NP.≤-reflexive (NP.+-comm (w ^ p * u) (u ^ p * w)))
      (NP.≤-trans (ordered p w u w≤u) (NP.≤-reflexive (trans (cong₂ _+_ (NP.*-comm (u ^ p) u) (NP.*-comm (w ^ p) w)) (NP.+-comm (u * u ^ p) (w * w ^ p)))))

-- (k + 1)·w·uᵏ ≤ wᵏ⁺¹ + k·uᵏ⁺¹ (`Sample.tangent_le`).
tangent : ∀ u w k → suc k * w * u ^ k ≤ w ^ suc k + k * u ^ suc k
tangent u w zero = NP.≤-reflexive (base u w)
  where
  base : ∀ u w → 1 * w * u ^ 0 ≡ w ^ 1 + 0 * u ^ 1
  base u w = trans (cong (_* 1) (NP.+-identityʳ w)) (sym (NP.+-identityʳ (w * 1)))
tangent u w (suc k) = begin
  suc (suc k) * w * u ^ suc k                       ≡⟨ e₁ k w u (u ^ k) ⟩
  suc k * w * u ^ k * u + w * u ^ suc k             ≤⟨ NP.+-monoˡ-≤ (w * u ^ suc k) (NP.*-monoˡ-≤ u (tangent u w k)) ⟩
  (w ^ suc k + k * u ^ suc k) * u + w * u ^ suc k   ≡⟨ e₂ k (w ^ suc k) (u ^ suc k) u w ⟩
  (w ^ suc k * u + u ^ suc k * w) + k * (u * u ^ suc k) ≤⟨ NP.+-monoˡ-≤ (k * (u * u ^ suc k)) (rearrange (suc k) u w) ⟩
  w ^ suc (suc k) + u ^ suc (suc k) + k * (u * u ^ suc k) ≡⟨ e₃ k (w ^ suc (suc k)) (u * u ^ suc k) ⟩
  w ^ suc (suc k) + suc k * u ^ suc (suc k) ∎
  where
  open NP.≤-Reasoning
  e₁ : ∀ k w u U → suc (suc k) * w * (u * U) ≡ suc k * w * U * u + w * (u * U)
  e₁ = solve-∀
  e₂ : ∀ k W U u w → (W + k * U) * u + w * U ≡ (W * u + U * w) + k * (u * U)
  e₂ = solve-∀
  e₃ : ∀ k W V → W + V + k * V ≡ W + suc k * V
  e₃ = solve-∀

sum : ∀ {m} → (Fin m → ℕ) → ℕ
sum {zero} x = 0
sum {suc m} x = x zero + sum (λ j → x (suc j))

private
  -- C(m, k + 1) + k·C(m + 1, k + 1) = m·C(m, k).
  binomial : ∀ m k → choose m (suc k) + k * choose (suc m) (suc k) ≡ m * choose m k
  binomial m k = NP.+-cancelˡ-≡ (choose m k) _ _ (begin
    choose m k + (choose m (suc k) + k * Q) ≡⟨ e₁ (choose m k) (choose m (suc k)) k ⟩
    Q * suc k                               ≡⟨ absorb m k ⟩
    suc m * choose m k                      ≡⟨⟩
    choose m k + m * choose m k ∎)
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    Q = choose (suc m) (suc k)
    e₁ : ∀ a b k → a + (b + k * (a + b)) ≡ (a + b) * suc k
    e₁ = solve-∀

  -- The scaled step: with U = (m+1)T, W = m(y+T), Q = C(m+1, k+1),
  --   C(m, k+1)·U^(k+1) + C(m, k)·Uᵏ·m(m+1)y ≤ Q·W^(k+1).
  scaled : ∀ m k y T →
    choose m (suc k) * ((suc m * T) ^ suc k) + choose m k * (suc m * T) ^ k * (m * suc m * y)
      ≤ choose (suc m) (suc k) * (m * (y + T)) ^ suc k
  scaled m k y T = NP.+-cancelʳ-≤ (k * Q * (U * P)) _ _ (begin
    c1 * (U * P) + c0 * P * (m * suc m * y) + k * Q * (U * P)
      ≡⟨ e₁ c1 (k * Q) (U * P) (c0 * P * (m * suc m * y)) ⟩
    (c1 + k * Q) * (U * P) + c0 * P * (m * suc m * y)
      ≡⟨ cong (λ z → z * (U * P) + c0 * P * (m * suc m * y)) (binomial m k) ⟩
    m * c0 * (U * P) + c0 * P * (m * suc m * y)
      ≡⟨ e₂ m c0 T P y ⟩
    (suc m * c0) * (W * P)
      ≡⟨ cong (_* (W * P)) (sym (absorb m k)) ⟩
    Q * suc k * (W * P)
      ≡⟨ e₃ Q (suc k) W P ⟩
    Q * (suc k * W * P)
      ≤⟨ NP.*-monoʳ-≤ Q (tangent U W k) ⟩
    Q * (W ^ suc k + k * (U * P))
      ≡⟨ e₄ Q (W ^ suc k) k (U * P) ⟩
    Q * W ^ suc k + k * Q * (U * P) ∎)
    where
    open NP.≤-Reasoning
    open import Function.Base using (_⟨_⟩_)
    c0 = choose m k
    c1 = choose m (suc k)
    Q = choose (suc m) (suc k)
    U = suc m * T
    W = m * (y + T)
    P = U ^ k
    e₁ : ∀ a b X Y → a * X + Y + b * X ≡ (a + b) * X + Y
    e₁ = solve-∀
    e₂ : ∀ m c T P y → m * c * (suc m * T * P) + c * P * (m * suc m * y) ≡ suc m * c * (m * (y + T) * P)
    e₂ = solve-∀
    e₃ : ∀ Q s W P → Q * s * (W * P) ≡ Q * (s * W * P)
    e₃ = solve-∀
    e₄ : ∀ Q V k X → Q * (V + k * X) ≡ Q * V + k * Q * X
    e₄ = solve-∀

-- m^k·e_k(x) ≤ C(m, k)·(Σx)^k (`Sample.esymm_le`, cross-multiplied).
esymm-le : ∀ {m} (x : Fin m → ℕ) k → m ^ k * elementary k x ≤ choose m k * sum x ^ k
esymm-le x zero = NP.≤-refl
esymm-le {zero} x (suc k) = z≤n
esymm-le {suc zero} x (suc zero) = NP.≤-reflexive (e (x zero))
  where
  e : ∀ y → 1 * (y * 1) ≡ 1 * ((y + 0) * 1)
  e = solve-∀
esymm-le {suc zero} x (suc (suc k)) = NP.≤-trans (NP.≤-reflexive (trans (cong (1 ^ suc (suc k) *_) (NP.*-zeroʳ (x zero))) (NP.*-zeroʳ (1 ^ suc (suc k))))) z≤n
esymm-le {suc (suc m)} x (suc k) = NP.*-cancelˡ-≤ o {{NP.m^n≢0 n (suc k)}} (begin
  o * (suc n ^ suc k * (E1 + y * E0))
    ≡⟨ e₁ n a b E1 y E0 ⟩
  suc n * a * (n ^ suc k * E1) + n * suc n * y * a * (b * E0)
    ≤⟨ NP.+-mono-≤ (NP.*-monoʳ-≤ (suc n * a) (esymm-le xs (suc k))) (NP.*-monoʳ-≤ (n * suc n * y * a) (esymm-le xs k)) ⟩
  suc n * a * (c1 * (T * t)) + n * suc n * y * a * (c0 * t)
    ≡⟨ e₂ n a c0 c1 T t y ⟩
  c1 * (suc n * T * (a * t)) + c0 * (a * t) * (n * suc n * y)
    ≡⟨ cong (λ z → c1 * (suc n * T * z) + c0 * z * (n * suc n * y)) (sym (NP.^-distribʳ-* k (suc n) T)) ⟩
  c1 * ((suc n * T) ^ suc k) + c0 * (suc n * T) ^ k * (n * suc n * y)
    ≤⟨ scaled n k y T ⟩
  choose (suc n) (suc k) * (n * (y + T)) ^ suc k
    ≡⟨ cong (choose (suc n) (suc k) *_) (NP.^-distribʳ-* (suc k) n (y + T)) ⟩
  choose (suc n) (suc k) * (o * (y + T) ^ suc k)
    ≡⟨ e₃ (choose (suc n) (suc k)) o ((y + T) ^ suc k) ⟩
  o * (choose (suc n) (suc k) * (y + T) ^ suc k) ∎)
  where
  open NP.≤-Reasoning
  n = suc m
  o = n ^ suc k
  xs = λ j → x (suc j)
  y = x zero
  T = sum xs
  t = T ^ k
  a = suc n ^ k
  b = n ^ k
  c0 = choose n k
  c1 = choose n (suc k)
  E1 = elementary (suc k) xs
  E0 = elementary k xs
  e₁ : ∀ n a b E1 y E0 → n * b * (suc n * a * (E1 + y * E0)) ≡ suc n * a * (n * b * E1) + n * suc n * y * a * (b * E0)
  e₁ = solve-∀
  e₂ : ∀ n a c0 c1 T t y → suc n * a * (c1 * (T * t)) + n * suc n * y * a * (c0 * t) ≡ c1 * (suc n * T * (a * t)) + c0 * (a * t) * (n * suc n * y)
  e₂ = solve-∀
  e₃ : ∀ Q o V → Q * (o * V) ≡ o * (Q * V)
  e₃ = solve-∀

-- Example: x = (1, 2, 3), k = 2: 3²·e₂ = 9·11 = 99 ≤ C(3,2)·6² = 108.
private
  example : 3 ^ 2 * elementary {3} 2 (λ { zero → 1 ; (suc zero) → 2 ; (suc (suc zero)) → 3 }) ≡ 99
  example = refl

------------------------------------------------------------------------
-- Slice expectations of products (`fw-product`).
--
-- Σ_{|v| = w} Π_{i : vᵢ} xᵢ = e_w(x) (`slice-elementary`): the sum of a
-- product over the weight-w vectors is the elementary symmetric
-- polynomial. With `esymm-le`, for X uniform of weight w,
--   m^w·Σ_{|v| = w} Π_{i∈v} xᵢ ≤ C(m, w)·(Σx)^w,
-- i.e. E[Π_{i∈X} xᵢ] ≤ (mean x)^w (`fw-product`).

open import Data.Bool.Base using (if_then_else_; true; false)
open import Probability.FixedWeight as FW using (Vector; vectors; weight; tail; cons)
open import Probability.ListTotals using (total-++; total-map; total-scale)

prod : ∀ {m} → (Fin m → ℕ) → Vector m → ℕ
prod {zero} x v = 1
prod {suc m} x v = (if v zero then x zero else 1) * prod (λ j → x (suc j)) (tail v)

slice : ∀ {m} → ℕ → (Fin m → ℕ) → ℕ
slice {m} w x = FW.total (λ v → if weight v Data.Nat.Base.≡ᵇ w then prod x v else 0) (vectors m)
  where import Data.Nat.Base

slice-elementary : ∀ {m} w (x : Fin m → ℕ) → slice w x ≡ elementary w x
slice-elementary {zero} zero x = refl
slice-elementary {zero} (suc w) x = refl
slice-elementary {suc m} w x =
  trans (total-++ g (Data.List.Base.map (cons false) (vectors m)) (Data.List.Base.map (cons true) (vectors m)))
    (trans (cong₂ _+_ (trans (total-map g (cons false) (vectors m)) (FW.total-cong off (vectors m)))
                      (trans (total-map g (cons true) (vectors m)) (FW.total-cong on (vectors m))))
      (step w))
  where
  import Data.List.Base
  import Data.Nat.Base
  open Data.Nat.Base using (_≡ᵇ_)
  xs = λ j → x (suc j)
  g = λ v → if weight v ≡ᵇ w then prod x v else 0
  -- v ↦ cons false v keeps the weight and the product.
  off : ∀ v → g (cons false v) ≡ (if weight v ≡ᵇ w then prod xs v else 0)
  off v with weight v ≡ᵇ w
  ... | true = NP.+-identityʳ (prod xs v)
  ... | false = refl
  on : ∀ v → g (cons true v) ≡ (if suc (weight v) ≡ᵇ w then x zero * prod xs v else 0)
  on v = refl
  step : ∀ w → FW.total (λ v → if weight v ≡ᵇ w then prod xs v else 0) (vectors m)
             + FW.total (λ v → if suc (weight v) ≡ᵇ w then x zero * prod xs v else 0) (vectors m)
             ≡ elementary w x
  step zero = trans (cong₂ _+_ (slice-elementary zero xs) (FW.total-cong (λ _ → refl) (vectors m) ⟨ trans ⟩ zeros (vectors m))) refl
    where
    open import Function.Base using (_⟨_⟩_)
    zeros : ∀ vs → FW.total (λ (v : Vector m) → 0) vs ≡ 0
    zeros [] = refl
    zeros (_ ∷ vs) = zeros vs
  step (suc k) = cong₂ _+_ (slice-elementary (suc k) xs)
    (trans (FW.total-cong (λ v → gate v) (vectors m))
      (trans (total-scale (x zero) (λ v → if weight v ≡ᵇ k then prod xs v else 0) (vectors m))
        (cong (x zero *_) (slice-elementary k xs))))
    where
    gate : ∀ v → (if weight v ≡ᵇ k then x zero * prod xs v else 0) ≡ x zero * (if weight v ≡ᵇ k then prod xs v else 0)
    gate v with weight v ≡ᵇ k
    ... | true = refl
    ... | false = sym (NP.*-zeroʳ (x zero))

fw-product : ∀ {m} w (x : Fin m → ℕ) → m ^ w * slice w x ≤ choose m w * sum x ^ w
fw-product {m} w x = subst (λ z → m ^ w * z ≤ choose m w * sum x ^ w) (sym (slice-elementary w x)) (esymm-le x w)
  where open import Relation.Binary.PropositionalEquality using (subst)

------------------------------------------------------------------------
-- Chernoff certificate for sampling without replacement (`fw-exp-tail`).
--
-- For costs c : Fin m → ℕ, threshold h and base q ≥ 1,
--   m^w·q^h·#{|v| = w : Σ_{i∈v} cᵢ ≥ h} ≤ C(m, w)·(Σᵢ q^(cᵢ))^w,
-- i.e. Pr[Σ_{i∈X} cᵢ ≥ h]·q^h ≤ (mean q^c)^w for X uniform of weight w.
-- Markov's inequality for q^(Σ c) plus `fw-product`; exact, no exp/log.
-- (Rational q = a/b follows by applying it to b-scaled costs; not done.)

cost : ∀ {m} → (Fin m → ℕ) → Vector m → ℕ
cost {zero} c v = 0
cost {suc m} c v = (if v zero then c zero else 0) + cost (λ j → c (suc j)) (tail v)

prod-pow : ∀ {m} q (c : Fin m → ℕ) v → prod (λ i → q ^ c i) v ≡ q ^ cost c v
prod-pow {zero} q c v = refl
prod-pow {suc m} q c v with v zero
... | true = trans (cong (q ^ c zero *_) (prod-pow q (λ j → c (suc j)) (tail v))) (sym (NP.^-distribˡ-+-* q (c zero) _))
... | false = trans (NP.+-identityʳ _) (prod-pow q (λ j → c (suc j)) (tail v))

fw-exp-tail : ∀ {m} w h q (c : Fin m → ℕ) → 1 ≤ q →
  m ^ w * (q ^ h * FW.count (λ v → (weight v Data.Nat.Base.≡ᵇ w) Data.Bool.Base.∧ (h Data.Nat.Base.≤ᵇ cost c v)) (vectors m))
    ≤ choose m w * sum (λ i → q ^ c i) ^ w
fw-exp-tail {m} w h q c q≥1 = NP.≤-trans (NP.*-monoʳ-≤ (m ^ w) markov) (fw-product w (λ i → q ^ c i))
  where
  import Data.Nat.Base
  import Data.Bool.Base
  open Data.Nat.Base using (_≡ᵇ_; _≤ᵇ_)
  open Data.Bool.Base using (_∧_)
  pointwise : ∀ v → q ^ h * (if (weight v ≡ᵇ w) ∧ (h ≤ᵇ cost c v) then 1 else 0)
                    ≤ (if weight v ≡ᵇ w then prod (λ i → q ^ c i) v else 0)
  pointwise v with weight v ≡ᵇ w | h ≤ᵇ cost c v in le
  ... | false | _ = NP.≤-reflexive (NP.*-zeroʳ (q ^ h))
  ... | true | false = NP.≤-trans (NP.≤-reflexive (NP.*-zeroʳ (q ^ h))) z≤n
  ... | true | true = NP.≤-trans (NP.≤-reflexive (NP.*-identityʳ (q ^ h)))
      (NP.≤-trans (NP.^-monoʳ-≤ q {{Data.Nat.Base.>-nonZero q≥1}} (NP.≤ᵇ⇒≤ h (cost c v) (subst T (sym le) _))) (NP.≤-reflexive (sym (prod-pow q c v))))
    where
    open import Relation.Binary.PropositionalEquality using (subst)
    open Data.Bool.Base using (T)
  markov : q ^ h * FW.count (λ v → (weight v ≡ᵇ w) ∧ (h ≤ᵇ cost c v)) (vectors m) ≤ slice w (λ i → q ^ c i)
  markov = NP.≤-trans (NP.≤-reflexive (trans (cong (q ^ h *_) (FW.count-total _ (vectors m))) (sym (total-scale (q ^ h) _ (vectors m)))))
    (Probability.Finite.total-mono pointwise (vectors m))
    where import Probability.Finite

------------------------------------------------------------------------
-- Rational base q = a/b ≥ 1 (`fw-rational-tail`).
--
-- With costs cᵢ ≤ M and natural weights zᵢ = a^(cᵢ)·b^(M − cᵢ),
--   m^w·a^h·b^(wM − h)·#{|v| = w : Σ_{i∈v} cᵢ ≥ h} ≤ C(m, w)·(Σᵢ zᵢ)^w.
-- Dividing by b^(wM)·m^w·C(m, w) gives Pr[Σ_{i∈X} cᵢ ≥ h]·q^h ≤ (mean q^c)^w.
-- The proof is `fw-product` applied to z; no rational arithmetic.

private
  prod-* : ∀ {m} (f g : Fin m → ℕ) v → prod (λ i → f i * g i) v ≡ prod f v * prod g v
  prod-* {zero} f g v = refl
  prod-* {suc m} f g v with v zero
  ... | true = trans (cong (f zero * g zero *_) (prod-* (λ j → f (suc j)) (λ j → g (suc j)) (tail v))) (sh (f zero) (g zero) _ _)
    where
    sh : ∀ a b p q → a * b * (p * q) ≡ a * p * (b * q)
    sh = solve-∀
  ... | false = trans (NP.*-identityˡ _) (trans (prod-* (λ j → f (suc j)) (λ j → g (suc j)) (tail v))
      (sym (cong₂ _*_ (NP.*-identityˡ (prod (λ j → f (suc j)) (tail v))) (NP.*-identityˡ (prod (λ j → g (suc j)) (tail v))))))

  -- Σ_{i∈v} (M − cᵢ) + Σ_{i∈v} cᵢ = |v|·M when every cᵢ ≤ M.
  cost-complement : ∀ {m} M (c : Fin m → ℕ) → (∀ i → c i ≤ M) → ∀ v →
    cost (λ i → M Data.Nat.Base.∸ c i) v + cost c v ≡ weight v * M
  cost-complement {zero} M c le v = refl
  cost-complement {suc m} M c le v with v zero
  ... | true = trans (sh (M Data.Nat.Base.∸ c zero) (c zero) _ _)
      (trans (cong₂ _+_ (NP.m∸n+n≡m (le zero)) (cost-complement M (λ j → c (suc j)) (λ j → le (suc j)) (tail v))) refl)
    where
    import Data.Nat.Base
    sh : ∀ x y p q → x + p + (y + q) ≡ x + y + (p + q)
    sh = solve-∀
  ... | false = cost-complement M (λ j → c (suc j)) (λ j → le (suc j)) (tail v)

fw-rational-tail : ∀ {m} w h M a b (c : Fin m → ℕ) → (∀ i → c i ≤ M) → b ≤ a →
  m ^ w * (a ^ h * b ^ (w * M Data.Nat.Base.∸ h) * FW.count (λ v → (weight v Data.Nat.Base.≡ᵇ w) Data.Bool.Base.∧ (h Data.Nat.Base.≤ᵇ cost c v)) (vectors m))
    ≤ choose m w * sum (λ i → a ^ c i * b ^ (M Data.Nat.Base.∸ c i)) ^ w
fw-rational-tail {m} w h M a b c le b≤a = NP.≤-trans (NP.*-monoʳ-≤ (m ^ w) markov) (fw-product w z)
  where
  import Data.Nat.Base
  import Data.Bool.Base
  open Data.Nat.Base using (_≡ᵇ_; _≤ᵇ_; _∸_)
  open Data.Bool.Base using (_∧_)
  open import Relation.Binary.PropositionalEquality using (subst)
  z = λ i → a ^ c i * b ^ (M ∸ c i)
  K = a ^ h * b ^ (w * M ∸ h)
  -- a^h·b^(K−h) ≤ a^C·b^D when C = h + d and C + D = wM.
  large : ∀ v → weight v ≡ w → h ≤ cost c v → K ≤ prod z v
  large v wv h≤C with NP.m≤n⇒∃[o]m+o≡n h≤C
  ... | d , hd = begin
    a ^ h * b ^ (w * M ∸ h)          ≡⟨ cong (λ e → a ^ h * b ^ e) split ⟩
    a ^ h * b ^ (d + D)              ≡⟨ cong (a ^ h *_) (NP.^-distribˡ-+-* b d D) ⟩
    a ^ h * (b ^ d * b ^ D)          ≤⟨ NP.*-monoʳ-≤ (a ^ h) (NP.*-monoˡ-≤ (b ^ D) (NP.^-monoˡ-≤ d b≤a)) ⟩
    a ^ h * (a ^ d * b ^ D)          ≡⟨ sym (NP.*-assoc (a ^ h) (a ^ d) (b ^ D)) ⟩
    a ^ h * a ^ d * b ^ D            ≡⟨ cong (_* b ^ D) (trans (sym (NP.^-distribˡ-+-* a h d)) (cong (a ^_) hd)) ⟩
    a ^ cost c v * b ^ D             ≡⟨ cong₂ _*_ (sym (prod-pow a c v)) (sym (prod-pow b (λ i → M ∸ c i) v)) ⟩
    prod (λ i → a ^ c i) v * prod (λ i → b ^ (M ∸ c i)) v ≡⟨ sym (prod-* (λ i → a ^ c i) (λ i → b ^ (M ∸ c i)) v) ⟩
    prod z v ∎
    where
    open NP.≤-Reasoning
    D = cost (λ i → M ∸ c i) v
    total-eq : h + d + D ≡ w * M
    total-eq = trans (cong (_+ D) hd) (trans (NP.+-comm (cost c v) D) (trans (cost-complement M c le v) (cong (_* M) wv)))
    split : w * M ∸ h ≡ d + D
    split = trans (cong (_∸ h) (sym total-eq)) (trans (cong (_∸ h) (NP.+-assoc h d D)) (NP.m+n∸m≡n h (d + D)))
  pointwise : ∀ v → K * (if (weight v ≡ᵇ w) ∧ (h ≤ᵇ cost c v) then 1 else 0)
                    ≤ (if weight v ≡ᵇ w then prod z v else 0)
  pointwise v with weight v ≡ᵇ w in ew | h ≤ᵇ cost c v in le′
  ... | false | _ = NP.≤-reflexive (NP.*-zeroʳ K)
  ... | true | false = NP.≤-trans (NP.≤-reflexive (NP.*-zeroʳ K)) z≤n
  ... | true | true = NP.≤-trans (NP.≤-reflexive (NP.*-identityʳ K))
      (large v (NP.≡ᵇ⇒≡ (weight v) w (subst Data.Bool.Base.T (sym ew) _)) (NP.≤ᵇ⇒≤ h (cost c v) (subst Data.Bool.Base.T (sym le′) _)))
  markov : K * FW.count (λ v → (weight v ≡ᵇ w) ∧ (h ≤ᵇ cost c v)) (vectors m) ≤ slice w z
  markov = NP.≤-trans (NP.≤-reflexive (trans (cong (K *_) (FW.count-total _ (vectors m))) (sym (total-scale K _ (vectors m)))))
    (Probability.Finite.total-mono pointwise (vectors m))
    where import Probability.Finite
