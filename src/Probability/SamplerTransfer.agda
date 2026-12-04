{-# OPTIONS --safe --without-K #-}
-- Transferring event bounds from uniform samples to approximate samplers.
--
-- A sampler is a function f from a finite set of seeds (with a sum Σ over
-- seeds, `Summation`) to a finite set X (with an exact enumeration,
-- `Enumeration`). If its counts are dominated pointwise,
--   #{s : f s = x} ≤ u(x)   for every x,
-- then for every nonnegative g (`Transfer.transfer`)
--   Σ_s g(f s) ≤ Σ_x u(x)·g(x).
-- Sums and enumerations are closed under products (`product`, `pairs`),
-- and dominations multiply (`product-bound`). So independent samplers
-- compose: their joint counts are dominated by the product of the bounds.
--
-- For the Floyd–Lemire fixed-weight sampler (`Probability.FloydLemire`)
-- the bound is u(S) = Π τ · [|S| = k] · k!, and C(k + r, k)·k! is the
-- number of choice sequences (`choose-falling`). `triple` states the
-- bound for three independent samples, as used for (r₁, r₂, e) in HQC
-- encryption: with τ_max = Π τ · Π M / N^k,
--   Pr_sampler[E] ≤ τ_max³ · Pr_uniform[E]
-- for every event E on triples of weight-k words.
module Probability.SamplerTransfer where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _≡ᵇ_; _!; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false; _∧_; not; _xor_; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; map; _++_; cartesianProduct)
open import Data.Fin.Base using (Fin)
open import Data.Unit.Base using (⊤; tt)
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (Vector; cons; tail; vectors; weight; total; total-cong; total-+; choose)
open import Probability.ListTotals using (total-++; total-map; total-cartesian; total-scale)
open import Probability.Counting using (indicator)
open import Probability.Floyd using (agree; agree-complete; same; product)
import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring NP.+-*-commutativeSemiring) as ΣF

------------------------------------------------------------------------
-- Sums over seeds.

record Summation (S : Set) : Set where
  field
    Σ : (S → ℕ) → ℕ
    Σ-cong : ∀ {f g : S → ℕ} → (∀ s → f s ≡ g s) → Σ f ≡ Σ g
    Σ-+ : ∀ (f g : S → ℕ) → Σ (λ s → f s + g s) ≡ Σ f + Σ g
    Σ-scale : ∀ c (f : S → ℕ) → Σ (λ s → c * f s) ≡ c * Σ f

  Σ-mono : ∀ {f g : S → ℕ} → (∀ s → f s ≤ g s) → Σ f ≤ Σ g
  Σ-mono {f} {g} le = subst (Σ f ≤_) (trans (sym (Σ-+ f (λ s → g s ∸ f s))) (Σ-cong (λ s → NP.m+[n∸m]≡n (le s)))) (NP.m≤m+n (Σ f) _)

  -- Σ_s c·f s with the constant on the right.
  Σ-scaleʳ : ∀ c (f : S → ℕ) → Σ (λ s → f s * c) ≡ Σ f * c
  Σ-scaleʳ c f = trans (Σ-cong (λ s → NP.*-comm (f s) c)) (trans (Σ-scale c f) (NP.*-comm c (Σ f)))

  Σ-total : ∀ {A : Set} (h : S → A → ℕ) xs → Σ (λ s → total (h s) xs) ≡ total (λ x → Σ (λ s → h s x)) xs
  Σ-total h [] = Σ-scale 0 (λ _ → 0)
  Σ-total h (x ∷ xs) = trans (Σ-+ (λ s → h s x) (λ s → total (h s) xs)) (cong (Σ (λ s → h s x) +_) (Σ-total h xs))

open Summation public

unit : Summation ⊤
unit = record { Σ = λ g → g tt ; Σ-cong = λ e → e tt ; Σ-+ = λ f g → refl ; Σ-scale = λ c f → refl }

fin : ∀ N → Summation (Fin N)
fin N = record
  { Σ = ΣF.sum {N}
  ; Σ-cong = λ e → ΣF.sum-cong-≋ {N} e
  ; Σ-+ = λ f g → ΣF.∑-distrib-+ {N} f g
  ; Σ-scale = λ c f → sym (ΣF.*-distribˡ-sum {N} c f) }

product-sum : ∀ {A B : Set} → Summation A → Summation B → Summation (A × B)
product-sum SA SB = record
  { Σ = λ f → Σ SA (λ a → Σ SB (λ b → f (a , b)))
  ; Σ-cong = λ e → Σ-cong SA (λ a → Σ-cong SB (λ b → e (a , b)))
  ; Σ-+ = λ f g → trans (Σ-cong SA (λ a → Σ-+ SB _ _)) (Σ-+ SA _ _)
  ; Σ-scale = λ c f → trans (Σ-cong SA (λ a → Σ-scale SB c _)) (Σ-scale SA c _) }

------------------------------------------------------------------------
-- Exact enumerations.

record Enumeration (X : Set) : Set where
  field
    elements : List X
    eq : X → X → Bool
    eq-refl : ∀ x → eq x x ≡ true

  -- g does not distinguish equal elements.
  Respects : (X → ℕ) → Set
  Respects g = ∀ {u v} → eq u v ≡ true → g u ≡ g v

  field
    -- Every element occurs exactly once, up to eq.
    exact : ∀ (g : X → ℕ) → Respects g → ∀ v → total (λ x → indicator (eq v x) * g x) elements ≡ g v

open Enumeration public

private
  indicator-∧ : ∀ a b c → indicator (a ∧ b) * c ≡ indicator a * (indicator b * c)
  indicator-∧ false b c = refl
  indicator-∧ true b c = sym (NP.+-identityʳ _)

  indicator-∧′ : ∀ a b → indicator (a ∧ b) ≡ indicator a * indicator b
  indicator-∧′ false b = refl
  indicator-∧′ true b = sym (NP.+-identityʳ _)

pairs : ∀ {X Y : Set} → Enumeration X → Enumeration Y → Enumeration (X × Y)
pairs EX EY = record
  { elements = cartesianProduct (elements EX) (elements EY)
  ; eq = λ p q → eq EX (proj₁ p) (proj₁ q) ∧ eq EY (proj₂ p) (proj₂ q)
  ; eq-refl = λ p → cong₂ _∧_ (eq-refl EX (proj₁ p)) (eq-refl EY (proj₂ p))
  ; exact = λ g resp v →
      trans (total-cartesian _ (elements EX) (elements EY))
      (trans (total-cong (λ x → trans (total-cong (λ y → indicator-∧ (eq EX (proj₁ v) x) (eq EY (proj₂ v) y) (g (x , y))) (elements EY))
                                      (total-scale (indicator (eq EX (proj₁ v) x)) _ (elements EY))) (elements EX))
      (trans (total-cong (λ x → cong (indicator (eq EX (proj₁ v) x) *_)
                (exact EY (λ y → g (x , y)) (λ e → resp (cong₂ _∧_ (eq-refl EX x) e)) (proj₂ v))) (elements EX))
             (exact EX (λ x → g (x , proj₂ v)) (λ e → resp (cong₂ _∧_ e (eq-refl EY (proj₂ v)))) (proj₁ v)))) }

-- Words of length n, compared coordinatewise.
words : ∀ n → Enumeration (Vector n)
words n = record { elements = vectors n ; eq = agree ; eq-refl = λ x → agree-complete x x (λ _ → refl) ; exact = exact-words }
  where
  zero-sum : ∀ {m} (g : Vector m → ℕ) → total (λ x → 0 * g x) (vectors m) ≡ 0
  zero-sum {m} g = total-scale 0 g (vectors m)

  exact-words : ∀ {m} (g : Vector m → ℕ) → (∀ {u v} → agree u v ≡ true → g u ≡ g v) → ∀ v →
    total (λ x → indicator (agree v x) * g x) (vectors m) ≡ g v
  exact-words {zero} g resp v = trans (NP.+-identityʳ _) (trans (NP.+-identityʳ _) (resp refl))
  exact-words {suc m} g resp v =
    trans (total-++ _ (map (cons false) (vectors m)) (map (cons true) (vectors m)))
    (trans (cong₂ _+_ (total-map _ (cons false) (vectors m)) (total-map _ (cons true) (vectors m)))
           (go (v Fin.zero) refl))
    where
    import Data.Fin.Base as Fin
    go : ∀ b → v Fin.zero ≡ b →
      total (λ x → indicator (same (v Fin.zero) false ∧ agree (tail v) x) * g (cons false x)) (vectors m)
        + total (λ x → indicator (same (v Fin.zero) true ∧ agree (tail v) x) * g (cons true x)) (vectors m) ≡ g v
    go false e rewrite e =
      trans (cong (total (λ x → indicator (agree (tail v) x) * g (cons false x)) (vectors m) +_) (zero-sum (λ x → g (cons true x)))) (trans (NP.+-identityʳ _) (trans (exact-words (λ x → g (cons false x)) resp (tail v))
        (resp (subst (λ c → same false c ∧ agree (tail v) (tail v) ≡ true) (sym e) (agree-complete (tail v) (tail v) (λ _ → refl))))))
    go true e rewrite e =
      trans (cong (_+ total (λ x → indicator (agree (tail v) x) * g (cons true x)) (vectors m)) (zero-sum (λ x → g (cons false x))))
        (trans (exact-words (λ x → g (cons true x)) resp (tail v))
          (resp (subst (λ c → same true c ∧ agree (tail v) (tail v) ≡ true) (sym e) (agree-complete (tail v) (tail v) (λ _ → refl)))))

------------------------------------------------------------------------
-- The transfer.

module Transfer {S X : Set} (SS : Summation S) (E : Enumeration X) (f : S → X) (u : X → ℕ)
  (bound : ∀ x → Σ SS (λ s → indicator (eq E (f s) x)) ≤ u x) where

  transfer : ∀ (g : X → ℕ) → Respects E g → Σ SS (λ s → g (f s)) ≤ total (λ x → u x * g x) (elements E)
  transfer g resp = subst (_≤ total (λ x → u x * g x) (elements E))
    (sym (trans (Σ-cong SS (λ s → sym (exact E g resp (f s)))) (trans (Σ-total SS _ (elements E))
      (total-cong (λ x → Σ-scaleʳ SS (g x) (λ s → indicator (eq E (f s) x))) (elements E)))))
    (total-mono (λ x → NP.*-monoˡ-≤ (g x) (bound x)) (elements E))
    where
    total-mono : ∀ {A : Set} {h k : A → ℕ} → (∀ x → h x ≤ k x) → ∀ xs → total h xs ≤ total k xs
    total-mono le [] = NP.≤-refl
    total-mono le (x ∷ xs) = NP.+-mono-≤ (le x) (total-mono le xs)

-- Independent samplers: the joint counts are dominated by the product.
product-bound : ∀ {SA SB X Y : Set} (A : Summation SA) (B : Summation SB) (EX : Enumeration X) (EY : Enumeration Y)
  (fA : SA → X) (fB : SB → Y) (uA : X → ℕ) (uB : Y → ℕ) →
  (∀ x → Σ A (λ s → indicator (eq EX (fA s) x)) ≤ uA x) → (∀ y → Σ B (λ s → indicator (eq EY (fB s) y)) ≤ uB y) →
  ∀ p → Σ (product-sum A B) (λ s → indicator (eq (pairs EX EY) (fA (proj₁ s) , fB (proj₂ s)) p)) ≤ uA (proj₁ p) * uB (proj₂ p)
product-bound A B EX EY fA fB uA uB bA bB (x , y) =
  subst (_≤ uA x * uB y)
    (sym (trans (Σ-cong A (λ a → trans (Σ-cong B (λ b → indicator-∧′ (eq EX (fA a) x) (eq EY (fB b) y)))
                                     (Σ-scale B (indicator (eq EX (fA a) x)) _)))
                (Σ-scaleʳ A _ (λ a → indicator (eq EX (fA a) x)))))
    (NP.*-mono-≤ (bA x) (bB y))

------------------------------------------------------------------------
-- C(k + r, k)·k! = Π_{M = r+1}^{r+k} M.

choose-absorb : ∀ n k → suc k * choose (suc n) (suc k) ≡ suc n * choose n k
choose-absorb zero zero = refl
choose-absorb zero (suc k) = NP.*-zeroʳ (suc (suc k))
choose-absorb (suc n) zero = trans (NP.+-identityʳ _) (trans (one (suc n)) (sym (NP.*-identityʳ (suc (suc n)))))
  where
  one : ∀ m → choose (suc m) 1 ≡ suc m
  one zero = refl
  one (suc m) = cong suc (one m)
choose-absorb (suc n) (suc k) =
  trans (step (choose (suc n) (suc k)) (choose (suc n) (suc (suc k))) (k))
  (trans (cong (λ t → choose (suc n) (suc k) + suc k * choose (suc n) (suc k) + t) (choose-absorb n (suc k)))
  (trans (cong (λ t → choose (suc n) (suc k) + t + suc n * choose n (suc k)) (choose-absorb n k))
         (fold (choose n k) (choose n (suc k)) n)))
  where
  step : ∀ a b k → suc (suc k) * (a + b) ≡ a + suc k * a + suc (suc k) * b
  step = solve-∀
  fold : ∀ p q n → (p + q) + suc n * p + suc n * q ≡ suc (suc n) * (p + q)
  fold = solve-∀

choose-falling : ∀ k r → choose (k + r) k * k ! ≡ product (λ M → M) k r
choose-falling zero r = refl
choose-falling (suc k) r =
  trans (shuffle (choose (suc (k + r)) (suc k)) k (k !))
  (trans (cong (_* k !) (choose-absorb (k + r) k))
  (trans (NP.*-assoc (suc (k + r)) (choose (k + r) k) (k !)) (cong (suc (k + r) *_) (choose-falling k r))))
  where
  shuffle : ∀ c k f → c * (suc k * f) ≡ (suc k * c) * f
  shuffle = solve-∀

------------------------------------------------------------------------
-- Three independent Floyd–Lemire samples.

module FloydTriple (N : ℕ) {{_ : NonZero N}} (k r : ℕ) where
  open import Probability.FloydLemire N using (Words; ΣW; sample; τ; sample-upper)

  seeds : ∀ j → Summation (Words j)
  seeds zero = unit
  seeds (suc j) = product-sum (fin N) (seeds j)

  ΣW≡ : ∀ j g → ΣW j g ≡ Σ (seeds j) g
  ΣW≡ zero g = refl
  ΣW≡ (suc j) g = ΣF.sum-cong-≋ {N} (λ w → ΣW≡ j (λ ws → g (w , ws)))

  -- The bound for one sample: Π τ · [|S| = k] · k!.
  u : Vector (k + r) → ℕ
  u S = product τ k r * (indicator (weight S ≡ᵇ k) * k !)

  one : ∀ S → Σ (seeds k) (λ ws → indicator (agree (sample k r ws) S)) ≤ u S
  one S = subst (_≤ u S) (ΣW≡ k _) (sample-upper k r S)

  E3 = pairs (pairs (words (k + r)) (words (k + r))) (words (k + r))
  S3 = product-sum (product-sum (seeds k) (seeds k)) (seeds k)

  draw : (Words k × Words k) × Words k → (Vector (k + r) × Vector (k + r)) × Vector (k + r)
  draw ((a , b) , c) = (sample k r a , sample k r b) , sample k r c

  triple-bound : ∀ p → Σ S3 (λ s → indicator (eq E3 (draw s) p)) ≤ (u (proj₁ (proj₁ p)) * u (proj₂ (proj₁ p))) * u (proj₂ p)
  triple-bound = product-bound (product-sum (seeds k) (seeds k)) (seeds k) (pairs (words (k + r)) (words (k + r))) (words (k + r))
    (λ s → sample k r (proj₁ s) , sample k r (proj₂ s)) (sample k r) (λ p → u (proj₁ p) * u (proj₂ p)) u
    (product-bound (seeds k) (seeds k) (words (k + r)) (words (k + r)) (sample k r) (sample k r) u u one one) one

  -- Σ over seed triples of g(sample, sample, sample)
  --   ≤ Σ over word triples of u(S₁)·u(S₂)·u(S₃)·g(S₁, S₂, S₃).
  triple : ∀ g → Respects E3 g → Σ S3 (λ s → g (draw s)) ≤ total (λ p → ((u (proj₁ (proj₁ p)) * u (proj₂ (proj₁ p))) * u (proj₂ p)) * g p) (elements E3)
  triple = Transfer.transfer S3 E3 draw _ triple-bound
