{-# OPTIONS --safe --without-K #-}
-- Finite factorial-moment inversion and the Bonferroni–Galambos
-- inequalities for the number of occurring events.
--
-- For a count N ∈ ℕ and j, r ∈ ℕ let
--   T(N, j, r) = Σ_{i=0}^{r} (−1)^i · C(j + i, j) · C(N, j + i)   (`T`).
-- Since C(N, j + i)·C(j + i, j) = C(N, j)·C(N − j, i) (`subsets`) and
-- Σ_{i ≤ r} (−1)^i C(m + 1, i) = (−1)^r C(m, r) (`alternating`),
--   T(N, j, r) = [N = j]                         if N ≤ j,
--   T(N, j, r) = C(N, j)·(−1)^r·C(N − j − 1, r)  if N > j.
-- Hence, pointwise (`sign`, `inversion`):
--   (−1)^r · (T(N, j, r) − [N = j]) ≥ 0,   and   T(N, j, r) = [N = j] when N − j ≤ r.
-- Averaging over any finite law with nonnegative weights replaces C(N, k)
-- by the binomial moment S_k = E[C(N, k)], which `FactorialMoments`
-- expresses as Σ_{|J| = k} Pr[⋀_{j∈J} A_j]. So, with
-- P_j = Pr[N = j] (`galambos`, `moment-inversion`):
--   (−1)^r · (Σ_{i ≤ r} (−1)^i C(j + i, j) S_{j+i} − P_j) ≥ 0,
-- an upper bound on P_j for even r and a lower bound for odd r, with
-- equality once r ≥ max N − j. Only finitely many moments occur, so no
-- series or analysis is needed.
-- References: J. Galambos, I. Simonelli, Bonferroni-type Inequalities with
-- Applications (Springer, 1996), §1.4 (inclusion–exclusion for exactly r
-- events, the Jordan formula) and §2.1; L. Comtet, Advanced Combinatorics
-- (1974), §4.2 (sieve formulas). Constructive finite counterpart of
-- `hasSum_signedFactorialMoment_inversion` in DeepMind's PaperLib
-- (Probability/Distributions/FactorialMomentDist.lean), which states the
-- series form for laws on ℕ.
module Probability.FactorialInversion where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -_; 0ℤ; 1ℤ; _-_; _≤_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Probability.FixedWeight using (choose)
open import Probability.SamplerTransfer using (choose-absorb)

------------------------------------------------------------------------
-- Binomial identities.

choose-below : ∀ N k → N ℕ.< k → choose N k ≡ 0
choose-below zero (suc k) _ = refl
choose-below (suc N) (suc k) (ℕ.s≤s lt) = cong₂ ℕ._+_ (choose-below N k lt) (choose-below N (suc k) (NP.m<n⇒m<1+n lt))

choose-self : ∀ N → choose N N ≡ 1
choose-self zero = refl
choose-self (suc N) = cong₂ ℕ._+_ (choose-self N) (choose-below N (suc N) (NP.n<1+n N))

-- Choosing j + i of N and then j of them is choosing j of N and then i
-- of the other N − j.
subsets : ∀ N j i → choose N (j + i) ℕ.* choose (j + i) j ≡ choose N j ℕ.* choose (N ∸ j) i
subsets N zero i = trans (NP.*-identityʳ _) (sym (NP.*-identityˡ _))
subsets zero (suc j) i = refl
subsets (suc N) (suc j) i = NP.*-cancelˡ-≡ _ _ (suc j) (trans step₁ (sym step₂))
  where
  open import Data.Nat.Tactic.RingSolver as NS using ()
  -- (j+1)·LHS = (N+1)·C(N, j+i)·C(j+i, j) = (N+1)·C(N, j)·C(N−j, i)
  step₁ : suc j ℕ.* (choose (suc N) (suc (j + i)) ℕ.* choose (suc (j + i)) (suc j))
        ≡ suc N ℕ.* (choose N j ℕ.* choose (N ∸ j) i)
  step₁ = trans (re₁ (suc j) (choose (suc N) (suc (j + i))) (choose (suc (j + i)) (suc j)))
    (trans (cong (choose (suc N) (suc (j + i)) ℕ.*_) (choose-absorb (j + i) j))
    (trans (re₂ (choose (suc N) (suc (j + i))) (suc (j + i)) (choose (j + i) j))
    (trans (cong (ℕ._* choose (j + i) j) (choose-absorb N (j + i)))
    (trans (NP.*-assoc (suc N) (choose N (j + i)) (choose (j + i) j))
           (cong (suc N ℕ.*_) (subsets N j i))))))
    where
    re₁ : ∀ a b c → a ℕ.* (b ℕ.* c) ≡ b ℕ.* (a ℕ.* c)
    re₁ = NS.solve-∀
    re₂ : ∀ b a c → b ℕ.* (a ℕ.* c) ≡ (a ℕ.* b) ℕ.* c
    re₂ = NS.solve-∀
  step₂ : suc j ℕ.* (choose (suc N) (suc j) ℕ.* choose (N ∸ j) i) ≡ suc N ℕ.* (choose N j ℕ.* choose (N ∸ j) i)
  step₂ = trans (sym (NP.*-assoc (suc j) (choose (suc N) (suc j)) (choose (N ∸ j) i))) (trans (cong (ℕ._* choose (N ∸ j) i) (choose-absorb N j)) (NP.*-assoc (suc N) (choose N j) (choose (N ∸ j) i)))

------------------------------------------------------------------------
-- Alternating sums.

alt : ℕ → ℤ
alt zero = 1ℤ
alt (suc i) = - alt i

alt-square : ∀ i → alt i ℤ.* alt i ≡ 1ℤ
alt-square zero = refl
alt-square (suc i) = trans (neg² (alt i)) (alt-square i)
  where
  neg² : ∀ a → (- a) ℤ.* (- a) ≡ a ℤ.* a
  neg² = solve-∀

-- A(m, r) = Σ_{i ≤ r} (−1)^i C(m, i).
A : ℕ → ℕ → ℤ
A m zero = 1ℤ
A m (suc r) = A m r ℤ.+ alt (suc r) ℤ.* + choose m (suc r)

A-empty : ∀ r → A 0 r ≡ 1ℤ
A-empty zero = refl
A-empty (suc r) = trans (cong (λ t → A 0 r ℤ.+ t) (ZP.*-zeroʳ (alt (suc r)))) (trans (ZP.+-identityʳ _) (A-empty r))

-- Σ_{i ≤ r} (−1)^i C(m + 1, i) = (−1)^r C(m, r).
alternating : ∀ m r → A (suc m) r ≡ alt r ℤ.* + choose m r
alternating m zero = refl
alternating m (suc r) = trans (cong₂ ℤ._+_ (alternating m r) (cong (λ c → - alt r ℤ.* c) (ZP.pos-+ (choose m r) (choose m (suc r)))))
  (step (alt r) (+ choose m r) (+ choose m (suc r)))
  where
  step : ∀ a b c → a ℤ.* b ℤ.+ (- a) ℤ.* (b ℤ.+ c) ≡ (- a) ℤ.* c
  step = solve-∀

------------------------------------------------------------------------
-- Truncated inversion sums.

-- T(N, j, r) = Σ_{i ≤ r} (−1)^i C(j + i, j) C(N, j + i).
T : ℕ → ℕ → ℕ → ℤ
T N j zero = + (choose (j + 0) j ℕ.* choose N (j + 0))
T N j (suc r) = T N j r ℤ.+ alt (suc r) ℤ.* + (choose (j + suc r) j ℕ.* choose N (j + suc r))

T-factor : ∀ N j r → T N j r ≡ + choose N j ℤ.* A (N ∸ j) r
T-factor N j zero = trans (cong +_ (trans (NP.*-comm (choose (j + 0) j) _) (subsets N j 0))) (trans (cong (λ t → + (choose N j ℕ.* t)) refl) (ZP.pos-* (choose N j) (choose (N ∸ j) 0)))
T-factor N j (suc r) = trans (cong₂ ℤ._+_ (T-factor N j r)
    (cong (λ t → alt (suc r) ℤ.* t) (trans (cong +_ (trans (NP.*-comm (choose (j + suc r) j) _) (subsets N j (suc r)))) (ZP.pos-* (choose N j) _))))
  (step (+ choose N j) (A (N ∸ j) r) (alt (suc r)) (+ choose (N ∸ j) (suc r)))
  where
  step : ∀ c a s d → c ℤ.* a ℤ.+ s ℤ.* (c ℤ.* d) ≡ c ℤ.* (a ℤ.+ s ℤ.* d)
  step = solve-∀

-- [N = j].
exact : ℕ → ℕ → ℤ
exact N j = if N ≡ᵇ j then 1ℤ else 0ℤ
  where open import Data.Bool.Base using (if_then_else_)

private
  open import Data.Bool.Base using (if_then_else_; true; false)
  ≡ᵇ-false : ∀ N j → N ≢ j → (N ≡ᵇ j) ≡ false
  ≡ᵇ-false N j ne with N ≡ᵇ j in e
  ... | false = refl
  ... | true = ⊥-elim (ne (NP.≡ᵇ⇒≡ N j (subst T′ (sym e) _)))
    where
    open import Data.Empty using (⊥-elim)
    open import Data.Bool.Base using () renaming (T to T′)
  ≡ᵇ-self : ∀ N → (N ≡ᵇ N) ≡ true
  ≡ᵇ-self zero = refl
  ≡ᵇ-self (suc N) = ≡ᵇ-self N

  -- The three cases of T − [N = j].
  data Case (N j : ℕ) : Set where
    below : N ℕ.< j → Case N j
    equal : N ≡ j → Case N j
    above : ∀ m → N ∸ j ≡ suc m → Case N j

  case : ∀ N j → Case N j
  case zero zero = equal refl
  case zero (suc j) = below (ℕ.s≤s ℕ.z≤n)
  case (suc N) zero = above N refl
  case (suc N) (suc j) with case N j
  ... | below lt = below (ℕ.s≤s lt)
  ... | equal e = equal (cong suc e)
  ... | above m e = above m e

  zero-diff : ∀ N j r → T N j r ≡ exact N j → alt r ℤ.* (T N j r - exact N j) ≡ 0ℤ
  zero-diff N j r e = trans (cong (λ t → alt r ℤ.* (t - exact N j)) e) (trans (cong (alt r ℤ.*_) (ZP.+-inverseʳ (exact N j))) (ZP.*-zeroʳ (alt r)))

  low : ∀ N j r → N ℕ.< j → T N j r ≡ exact N j
  low N j r lt = trans (T-factor N j r) (trans (cong (λ c → + c ℤ.* A (N ∸ j) r) (choose-below N j lt))
    (trans (ZP.*-zeroˡ (A (N ∸ j) r)) (sym (cong (λ b → if b then 1ℤ else 0ℤ) (≡ᵇ-false N j (λ e → NP.<⇒≢ lt e))))))

  same : ∀ N r → T N N r ≡ exact N N
  same N r = trans (T-factor N N r) (trans (cong₂ (λ c d → + c ℤ.* A d r) (choose-self N) (NP.n∸n≡0 N))
    (trans (ZP.*-identityˡ (A 0 r)) (trans (A-empty r) (sym (cong (λ b → if b then 1ℤ else 0ℤ) (≡ᵇ-self N))))))

  high : ∀ N j r m → N ∸ j ≡ suc m → T N j r ≡ + choose N j ℤ.* (alt r ℤ.* + choose m r)
  high N j r m e = trans (T-factor N j r) (trans (cong (λ d → + choose N j ℤ.* A d r) e) (cong (+ choose N j ℤ.*_) (alternating m r)))

  exact-high : ∀ N j m → N ∸ j ≡ suc m → exact N j ≡ 0ℤ
  exact-high N j m e = cong (λ b → if b then 1ℤ else 0ℤ) (≡ᵇ-false N j (λ { refl → NP.0≢1+n (trans (sym (NP.n∸n≡0 N)) e) }))

  sq : ∀ s c d → s ℤ.* s ≡ 1ℤ → s ℤ.* (c ℤ.* (s ℤ.* d) - 0ℤ) ≡ c ℤ.* d
  sq s c d e = trans (re s c d) (trans (cong (ℤ._* (c ℤ.* d)) e) (ZP.*-identityˡ _))
    where
    re : ∀ s c d → s ℤ.* (c ℤ.* (s ℤ.* d) - 0ℤ) ≡ (s ℤ.* s) ℤ.* (c ℤ.* d)
    re = solve-∀

-- (−1)^r (T(N, j, r) − [N = j]) ≥ 0.
sign : ∀ N j r → + 0 ≤ alt r ℤ.* (T N j r - exact N j)
sign N j r with case N j
... | below lt = ZP.≤-reflexive (sym (zero-diff N j r (low N j r lt)))
... | equal refl = ZP.≤-reflexive (sym (zero-diff N N r (same N r)))
... | above m e = subst (+ 0 ≤_)
    (sym (trans (cong (λ t → alt r ℤ.* (T N j r - t)) (exact-high N j m e))
         (trans (cong (λ t → alt r ℤ.* (t - 0ℤ)) (high N j r m e))
         (trans (sq (alt r) (+ choose N j) (+ choose m r) (alt-square r)) (sym (ZP.pos-* (choose N j) (choose m r)))))))
    (ℤ.+≤+ ℕ.z≤n)

-- T(N, j, r) = [N = j] once N − j ≤ r.
inversion : ∀ N j r → N ∸ j ℕ.≤ r → T N j r ≡ exact N j
inversion N j r le with case N j
... | below lt = low N j r lt
... | equal refl = same N r
... | above m e = trans (high N j r m e) (trans (cong (λ c → + choose N j ℤ.* (alt r ℤ.* + c)) (choose-below m r (subst (ℕ._≤ r) e le)))
    (trans (cong (+ choose N j ℤ.*_) (ZP.*-zeroʳ (alt r))) (trans (ZP.*-zeroʳ (+ choose N j)) (sym (exact-high N j m e)))))

------------------------------------------------------------------------
-- Averages over a finite weighted list.

module Moments {X : Set} (w N : X → ℕ) where
  Σ : (X → ℤ) → List X → ℤ
  Σ f [] = 0ℤ
  Σ f (x ∷ xs) = f x ℤ.+ Σ f xs

  -- S_k = Σ_x w(x)·C(N(x), k) and P_j = Σ_x w(x)·[N(x) = j].
  S : ℕ → List X → ℤ
  S k = Σ (λ x → + (w x ℕ.* choose (N x) k))

  P : ℕ → List X → ℤ
  P j = Σ (λ x → + w x ℤ.* exact (N x) j)

  -- Σ_{i ≤ r} (−1)^i C(j + i, j) S_{j+i}.
  truncation : ℕ → ℕ → List X → ℤ
  truncation j zero xs = + choose (j + 0) j ℤ.* S (j + 0) xs
  truncation j (suc r) xs = truncation j r xs ℤ.+ alt (suc r) ℤ.* (+ choose (j + suc r) j ℤ.* S (j + suc r) xs)

  private
    Σ-+ : ∀ f g xs → Σ (λ x → f x ℤ.+ g x) xs ≡ Σ f xs ℤ.+ Σ g xs
    Σ-+ f g [] = refl
    Σ-+ f g (x ∷ xs) = trans (cong (λ t → f x ℤ.+ g x ℤ.+ t) (Σ-+ f g xs)) (sw (f x) (g x) (Σ f xs) (Σ g xs))
      where
      sw : ∀ a b c d → a ℤ.+ b ℤ.+ (c ℤ.+ d) ≡ a ℤ.+ c ℤ.+ (b ℤ.+ d)
      sw = solve-∀

    Σ-scale : ∀ c f xs → Σ (λ x → c ℤ.* f x) xs ≡ c ℤ.* Σ f xs
    Σ-scale c f [] = sym (ZP.*-zeroʳ c)
    Σ-scale c f (x ∷ xs) = trans (cong (λ t → c ℤ.* f x ℤ.+ t) (Σ-scale c f xs)) (sym (ZP.*-distribˡ-+ c (f x) (Σ f xs)))

    Σ-cong : ∀ {f g} → (∀ x → f x ≡ g x) → ∀ xs → Σ f xs ≡ Σ g xs
    Σ-cong e [] = refl
    Σ-cong e (x ∷ xs) = cong₂ ℤ._+_ (e x) (Σ-cong e xs)

    Σ-sub : ∀ f g xs → Σ f xs - Σ g xs ≡ Σ (λ x → f x - g x) xs
    Σ-sub f g [] = refl
    Σ-sub f g (x ∷ xs) = trans (sw (f x) (Σ f xs) (g x) (Σ g xs)) (cong (λ t → f x - g x ℤ.+ t) (Σ-sub f g xs))
      where
      sw : ∀ a b c d → a ℤ.+ b - (c ℤ.+ d) ≡ a - c ℤ.+ (b - d)
      sw = solve-∀

    Σ-nonneg : ∀ f → (∀ x → + 0 ≤ f x) → ∀ xs → + 0 ≤ Σ f xs
    Σ-nonneg f h [] = ZP.≤-refl
    Σ-nonneg f h (x ∷ xs) = ZP.+-mono-≤ (h x) (Σ-nonneg f h xs)

    term : ∀ j k x → + choose (j + k) j ℤ.* + (w x ℕ.* choose (N x) (j + k)) ≡ + w x ℤ.* + (choose (j + k) j ℕ.* choose (N x) (j + k))
    term j k x = trans (sym (ZP.pos-* (choose (j + k) j) _)) (trans (cong +_ (re (choose (j + k) j) (w x) (choose (N x) (j + k)))) (ZP.pos-* (w x) _))
      where
      re : ∀ a b c → a ℕ.* (b ℕ.* c) ≡ b ℕ.* (a ℕ.* c)
      re = Data.Nat.Tactic.RingSolver.solve-∀
        where import Data.Nat.Tactic.RingSolver

  -- The truncation is the average of the pointwise truncation T.
  linear : ∀ j r xs → truncation j r xs ≡ Σ (λ x → + w x ℤ.* T (N x) j r) xs
  linear j zero xs = trans (sym (Σ-scale (+ choose (j + 0) j) _ xs)) (Σ-cong (term j 0) xs)
  linear j (suc r) xs = trans (cong₂ ℤ._+_ (linear j r xs)
      (trans (cong (alt (suc r) ℤ.*_) (trans (sym (Σ-scale (+ choose (j + suc r) j) _ xs)) (Σ-cong (term j (suc r)) xs)))
             (sym (Σ-scale (alt (suc r)) _ xs))))
    (trans (sym (Σ-+ _ _ xs)) (Σ-cong (λ x → re (+ w x) (T (N x) j r) (alt (suc r)) (+ (choose (j + suc r) j ℕ.* choose (N x) (j + suc r)))) xs))
    where
    re : ∀ a t s u → a ℤ.* t ℤ.+ s ℤ.* (a ℤ.* u) ≡ a ℤ.* (t ℤ.+ s ℤ.* u)
    re = solve-∀

  -- Bonferroni–Galambos: (−1)^r (truncation − P_j) ≥ 0.
  galambos : ∀ j r xs → + 0 ≤ alt r ℤ.* (truncation j r xs - P j xs)
  galambos j r xs = subst (+ 0 ≤_) (sym eq) (Σ-nonneg _ pointwise xs)
    where
    eq : alt r ℤ.* (truncation j r xs - P j xs) ≡ Σ (λ x → + w x ℤ.* (alt r ℤ.* (T (N x) j r - exact (N x) j))) xs
    eq = trans (cong (λ t → alt r ℤ.* (t - P j xs)) (linear j r xs))
      (trans (cong (alt r ℤ.*_) (Σ-sub _ _ xs))
      (trans (sym (Σ-scale (alt r) _ xs)) (Σ-cong (λ x → re (alt r) (+ w x) (T (N x) j r) (exact (N x) j)) xs)))
      where
      re : ∀ s a t e → s ℤ.* (a ℤ.* t - a ℤ.* e) ≡ a ℤ.* (s ℤ.* (t - e))
      re = solve-∀
    pointwise : ∀ x → + 0 ≤ + w x ℤ.* (alt r ℤ.* (T (N x) j r - exact (N x) j))
    pointwise x = subst (ℤ._≤ + w x ℤ.* (alt r ℤ.* (T (N x) j r - exact (N x) j))) (ZP.*-zeroʳ (+ w x))
      (ZP.*-monoˡ-≤-nonNeg (+ w x) (sign (N x) j r))

  -- Exact inversion once r ≥ N(x) − j for every x.
  moment-inversion : ∀ j r xs → (∀ x → N x ∸ j ℕ.≤ r) → truncation j r xs ≡ P j xs
  moment-inversion j r xs le = trans (linear j r xs) (Σ-cong (λ x → cong (+ w x ℤ.*_) (inversion (N x) j r (le x))) xs)

-- N = 3, j = 1: the truncations are 3, −3, 0 for r = 0, 1, 2, alternately
-- above and below [3 = 1] = 0, and exact from r = N − j = 2 on.
private
  open import Data.List.Base using (map)
  example : map (T 3 1) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ + 3 ∷ - (+ 3) ∷ 0ℤ ∷ 0ℤ ∷ []
  example = refl

  -- N uniform on {0, 1, 2, 3}, j = 1: P₁ = 1 (out of 4); truncations
  -- 6, −2, 1, 1 for r = 0, …, 3: above, below, then exact from
  -- r = max N − j = 2 (`moment-inversion`).
  open Moments {ℕ} (λ _ → 1) (λ n → n) using (truncation; P)
  weighted : map (λ r → truncation 1 r (0 ∷ 1 ∷ 2 ∷ 3 ∷ [])) (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ + 6 ∷ - (+ 2) ∷ + 1 ∷ + 1 ∷ []
  weighted = refl
  weighted-P : P 1 (0 ∷ 1 ∷ 2 ∷ 3 ∷ []) ≡ + 1
  weighted-P = refl
