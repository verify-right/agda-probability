{-# OPTIONS --safe --without-K #-}
-- Exact finite probability, computed by refl.
module Probability.Examples where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; _/_; 0ℚ; 1ℚ; ½)
open import Data.Nat.Base using (_%_)
open import Data.Fin.Base using (fromℕ<)
open import Data.Product.Base using (_,′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Probability.Rational
open import Probability.Distance

-- A fair three-sided die: Pr[outcome ≠ 0] = 2/3.
die : Distribution 3
die = uniform 2

nonzero : Fin 3 → Bool
nonzero zero = false
nonzero (suc _) = true

die-nonzero : Pr (weights die) nonzero ≡ + 2 / 3
die-nonzero = refl

-- Parity of a uniform element of Fin 4 is a fair coin.
parity : Fin 4 → Fin 2
parity zero = zero
parity (suc zero) = suc zero
parity (suc (suc zero)) = zero
parity (suc (suc (suc zero))) = suc zero

coin : (weights (pushforward parity (uniform 3)) zero ,′ weights (pushforward parity (uniform 3)) (suc zero)) ≡ (½ ,′ ½)
coin = refl

-- SD(fair coin, point mass) = ½.
coin-vs-point : SD (weights (uniform 1)) (weights (point zero)) ≡ ½
coin-vs-point = refl

-- Two-step sampling: draw i uniformly from Fin 2, then draw from Fin 3
-- uniformly if i = 0 and from {0} if i = 1. E[outcome] = ½·1 + ½·0 = ½.
step : Matrix 2 3
step zero = weights (uniform 2)
step (suc zero) = weights (point zero)

value : Fin 3 → ℚ
value i = + toℕ i / 1

two-step : E (weights (uniform 1) >>= step) value ≡ ½
two-step = refl

------------------------------------------------------------------------
-- Fixed-weight vectors, by enumerating all 2⁶ vectors.

open import Probability.FixedWeight as FW using (vectors; Event; weight; common; choose) renaming (count to countList)
open import Data.Nat.Base using (_≡ᵇ_)
open import Data.Bool.Base using (_∧_)

-- A = 111000.
A₆ : FW.Vector 6
A₆ i = toℕ i Data.Nat.Base.<ᵇ 3
  where import Data.Nat.Base

-- Weight-3 vectors meeting A₆ in exactly j = 0, 1, 2, 3 positions:
-- C(3,j)·C(3,3−j) = 1, 9, 9, 1, out of C(6,3) = 20.
overlaps : (countList (Event A₆ 3 0) (vectors 6) ,′ countList (Event A₆ 3 1) (vectors 6) ,′
            countList (Event A₆ 3 2) (vectors 6) ,′ countList (Event A₆ 3 3) (vectors 6)) ≡ (1 ,′ 9 ,′ 9 ,′ 1)
overlaps = refl

weight-three : countList (λ v → weight v ≡ᵇ 3) (vectors 6) ≡ 20
weight-three = refl

-- An odd overlap occurs for 9 + 1 = 10 of the 20 vectors.
odd-overlaps : countList (λ v → (weight v ≡ᵇ 3) ∧ FW.odd (common A₆ v)) (vectors 6) ≡ 10
odd-overlaps = refl

------------------------------------------------------------------------
-- Conditioning, products and composed distances.

open import Probability.Conditional using (given; block)
open import Data.Rational.Base using (NonZero)

-- A fair six-sided die; Pr[even | ≥ 3] = Pr[{4, 6} ∩ {3,…,6}] / Pr[{3,…,6}] = ½
-- (faces numbered 1..6 by toℕ + 1).
six : Distribution 6
six = uniform 5

even ≥3 : Fin 6 → Bool
even i = (toℕ i % 2) Data.Nat.Base.≡ᵇ 1
  where import Data.Nat.Base
≥3 i = 2 Data.Nat.Base.≤ᵇ toℕ i
  where import Data.Nat.Base

even-given-large : given (weights six) even ≥3 {{_}} ≡ ½
even-given-large = refl

-- Product of a fair and a biased coin against two fair coins:
-- SD = ¼ ≤ SD(fair, fair) + SD(biased, fair) = 0 + ¼.
biased : Distribution 2
biased = record { weights = b ; nonneg = λ { zero → toWitness {a? = 0ℚ QP.≤? b zero} _ ; (suc zero) → toWitness {a? = 0ℚ QP.≤? b (suc zero)} _ } ; normalized = refl }
  where
  import Data.Rational.Properties as QP
  open import Relation.Nullary.Decidable using (toWitness)
  b : Fin 2 → ℚ
  b zero = + 3 / 4
  b (suc zero) = + 1 / 4

product-distance : (SD₂ (weights (uniform 1) ⊗ weights biased) (weights (uniform 1) ⊗ weights (uniform 1)) ,′
                    SD (weights biased) (weights (uniform 1))) ≡ (+ 1 / 4 ,′ + 1 / 4)
product-distance = refl

-- Kernels differing only after outcome 1: SD(wK, wL) = ½·SD(K₁, L₁).
other : Matrix 2 3
other zero = weights (uniform 2)
other (suc zero) = weights (point (suc zero))

composed : (SD (weights (uniform 1) >>= step) (weights (uniform 1) >>= other) ,′ SD (step (suc zero)) (other (suc zero))) ≡ (½ ,′ 1ℚ)
composed = refl

------------------------------------------------------------------------
-- Factorial moments, counted over Fin 8 = {0, …, 7} with unit weights.

import Data.Nat.Properties as NP
import Probability.Counting as Count
open import Probability.FactorialMoments NP.+-*-commutativeSemiring as FM using (conjunction-sum) renaming (ofℕ to ofℕ′)

-- Aⱼ(ω): bit j of ω, for j = 0, 1, 2; N(ω) is the popcount of ω.
bit : Fin 3 → Fin 8 → Bool
bit zero ω = (toℕ ω % 2) Data.Nat.Base.≡ᵇ 1
  where import Data.Nat.Base
bit (suc zero) ω = ((toℕ ω Data.Nat.Base./ 2) % 2) Data.Nat.Base.≡ᵇ 1
  where import Data.Nat.Base
bit (suc (suc zero)) ω = (toℕ ω Data.Nat.Base./ 4) Data.Nat.Base.≡ᵇ 1
  where import Data.Nat.Base

-- E[C(N, 2)] = Σ_{j<j′} Pr[Aⱼ ∧ Aⱼ′] = 3·2 = 6 (four values with N = 2 give 1 each, ω = 7 gives 3).
second-factorial : (Count.E (λ _ → 1) (λ ω → ofℕ′ (choose (FM.count (λ j → bit j ω)) 2)) ,′ conjunction-sum (λ _ → 1) 2 bit (λ _ → true)) ≡ (6 ,′ 6)
second-factorial = refl

-- Piling-up: X = [outcome is 1] has Pr ¼ under `biased`, so bias
-- E[(−1)^X] = ½. For two independent copies, E[(−1)^(X ⊕ Y)] = ½·½ = ¼.
import Data.Rational.Properties as QP
open import Probability.Parity QP.+-*-commutativeRing using (sign)
open import Data.Bool.Base using (_xor_)

private
  is-one : Fin 2 → Bool
  is-one zero = false
  is-one (suc zero) = true

xor-bias : (E (weights biased) (λ i → sign (is-one i)) ,′ E₂ (weights biased ⊗ weights biased) (λ i j → sign (is-one i xor is-one j)))
  ≡ (½ ,′ + 1 / 4)
xor-bias = refl

import Data.Rational.Base as Q
open import Relation.Nullary.Decidable using (toWitness)
-- Lemire's multiply-shift reduction of 2 random bits to Fin 3:
-- r ↦ ⌊3r/4⌋ sends 0,1,2,3 to 0,0,1,2, giving weights (½, ¼, ¼). Every
-- weight is at most τ = 3/2 times the uniform weight ⅓, so any event has
-- probability at most 3/2 times its uniform probability (`dominated-Pr`).
private
  lemire : Fin 4 → Fin 3
  lemire zero = zero
  lemire (suc zero) = zero
  lemire (suc (suc zero)) = suc zero
  lemire (suc (suc (suc zero))) = suc (suc zero)

  τ : ℚ
  τ = + 3 / 2

  reduced : Distribution 3
  reduced = pushforward lemire (uniform 3)

  within : ∀ i → weights reduced i Q.≤ τ Q.* weights (uniform 2) i
  within zero = toWitness {a? = weights reduced zero QP.≤? τ Q.* weights (uniform 2) zero} _
  within (suc zero) = toWitness {a? = weights reduced (suc zero) QP.≤? τ Q.* weights (uniform 2) (suc zero)} _
  within (suc (suc zero)) = toWitness {a? = weights reduced (suc (suc zero)) QP.≤? τ Q.* weights (uniform 2) (suc (suc zero))} _

lemire-weights : (weights reduced zero ,′ weights reduced (suc zero)) ≡ (½ ,′ + 1 / 4)
lemire-weights = refl

lemire-dominated : ∀ A → Pr (weights reduced) A Q.≤ τ Q.* Pr (weights (uniform 2)) A
lemire-dominated = dominated-Pr {w = weights reduced} {v = weights (uniform 2)} τ within

-- Floyd's algorithm choosing 2 of 4 positions: each of the 4·3 = 12
-- choice sequences yields a 2-subset, and each 2-subset arises 2! = 2 times.
module FloydExample where
  open import Probability.Floyd using (floyd; Σ⟨_⟩; agree) renaming (uniform to equal-choices)
  open import Probability.Counting using () renaming (indicator to [_]ℕ)

  -- {0, 2} and the weight-3 subset {0, 1, 2}.
  S T : Fin 4 → Bool
  S zero = true
  S (suc (suc zero)) = true
  S _ = false
  T (suc (suc (suc zero))) = false
  T _ = true

  floyd-example : (Σ⟨ equal-choices ⟩ 2 2 (λ cs → [ agree (floyd 2 2 cs) S ]ℕ) ,′
                   Σ⟨ equal-choices ⟩ 2 2 (λ cs → [ agree (floyd 2 2 cs) T ]ℕ) ,′
                   Σ⟨ equal-choices ⟩ 2 2 (λ _ → 1)) ≡ (2 ,′ 0 ,′ 12)
  floyd-example = refl

-- Lemire's reduction of r < 16 to Fin 3: fibers of sizes 6, 5, 5, between
-- ⌊16/3⌋ = 5 and 6.
module LemireExample where
  import Probability.Lemire 16 3 as L

  fibers : (L.preimages 0 ,′ L.preimages 1 ,′ L.preimages 2) ≡ (6 ,′ 5 ,′ 5)
  fibers = refl

-- Floyd's algorithm on 4-bit words (N = 16), choosing 2 of 4 positions as
-- HQC's SampleFixedWeightVect does: {0, 2} arises from 40 of the 256 word
-- pairs, within the bounds 20·2! = 40 and 30·2! = 60.
module FloydLemireExample where
  open import Probability.Floyd using (floyd; Σ⟨_⟩; agree; product)
  open import Probability.Counting using () renaming (indicator to [_]ℕ)
  import Probability.FloydLemire 16 as FL

  hqc-style : (Σ⟨ FL.lemire ⟩ 2 2 (λ cs → [ agree (floyd 2 2 cs) FloydExample.S ]ℕ) ,′
               product FL.σ 2 2 ,′ product FL.τ 2 2) ≡ (40 ,′ 20 ,′ 30)
  hqc-style = refl

  -- The same count over the 256 pairs of 4-bit words.
  on-words : FL.ΣW 2 (λ ws → [ agree (FL.sample 2 2 ws) FloydExample.S ]ℕ) ≡ 40
  on-words = refl

-- The array form: choices (1, 0) give support [1, 1]; the backward loop
-- replaces the repeated entry 1 at index 0 by 0, giving {0, 1}.
module FloydSupportExample where
  open import Probability.FloydSupport using (support)
  open import Data.List.Base using (List; []; _∷_)
  open import Data.Product.Base using (_,_)

  collision : support 0 2 2 (suc zero , zero , _) ≡ 0 ∷ 1 ∷ []
  collision = refl

-- Conditioning under two-sided domination: the Lemire-reduced weights
-- (½, ¼, ¼) satisfy ¾·u ≤ w ≤ 3/2·u against u = uniform on Fin 3. With
-- A = {0} and B = {0, 1}: Pr_w[A | B] = 2/3, Pr_u[A | B] = ½, and
-- ¾·2/3 ≤ 3/2·½.
module GivenDominated where
  open import Probability.Conditional using (given-dominated)

  private
    isZero notTwo : Fin 3 → Bool
    isZero zero = true
    isZero _ = false
    notTwo (suc (suc zero)) = false
    notTwo _ = true

    σ : ℚ
    σ = + 3 / 4

    above : ∀ i → σ Q.* weights (uniform 2) i Q.≤ weights reduced i
    above zero = toWitness {a? = σ Q.* weights (uniform 2) zero QP.≤? weights reduced zero} _
    above (suc zero) = toWitness {a? = σ Q.* weights (uniform 2) (suc zero) QP.≤? weights reduced (suc zero)} _
    above (suc (suc zero)) = toWitness {a? = σ Q.* weights (uniform 2) (suc (suc zero)) QP.≤? weights reduced (suc (suc zero))} _

  conditionals : (given (weights reduced) isZero notTwo ,′ given (weights (uniform 2)) isZero notTwo) ≡ (+ 2 / 3 ,′ ½)
  conditionals = refl

  transfer : σ Q.* given (weights reduced) isZero notTwo Q.≤ τ Q.* given (weights (uniform 2)) isZero notTwo
  transfer = given-dominated (weights reduced) (weights (uniform 2)) σ τ isZero notTwo
    (Distribution.nonneg reduced) (Distribution.nonneg (uniform 2))
    (toWitness {a? = 0ℚ QP.≤? σ} _) (toWitness {a? = 0ℚ QP.≤? τ} _) above within

-- Generating functions: X = toℕ on two independent uniform draws from
-- Fin 3. G_X(2) = (1 + 2 + 4)/3 = 7/3, so G_{X+Y}(2) = 49/9; Chernoff at
-- t = 2, a = 4 gives 16·Pr[X + Y ≥ 4] ≤ 49/9, i.e. Pr ≤ 49/144 (exactly 1/9).
module GeneratingFunctions where
  open import Probability.Generating semiring using (pgf; _^_; module Bounds)
  open Bounds ordered using (chernoff)

  private
    two : ℚ
    two = + 2 / 1

  single : pgf (weights (uniform 2)) toℕ two ≡ + 7 / 3
  single = refl

  -- The sum of two draws, as a distribution on its own: values 0..4 with
  -- weights 1, 2, 3, 2, 1 over 9.
  sum-law : Weights 5
  sum-law zero = + 1 / 9
  sum-law (suc zero) = + 2 / 9
  sum-law (suc (suc zero)) = + 3 / 9
  sum-law (suc (suc (suc zero))) = + 2 / 9
  sum-law (suc (suc (suc (suc zero)))) = + 1 / 9

  product-rule : (pgf sum-law toℕ two ,′ pgf (weights (uniform 2)) toℕ two Data.Rational.Base.* pgf (weights (uniform 2)) toℕ two) ≡ (+ 49 / 9 ,′ + 49 / 9)
  product-rule = refl

  tail-bound : two ^ 4 Data.Rational.Base.* Pr sum-law (λ i → 4 Data.Nat.Base.≤ᵇ toℕ i) Data.Rational.Base.≤ pgf sum-law toℕ two
  tail-bound = chernoff toℕ (toWitness {a? = 1ℚ QP.≤? two} _) 4 (λ i → nonneg-sum i)
    where
    nonneg-sum : ∀ i → 0ℚ Data.Rational.Base.≤ sum-law i
    nonneg-sum zero = toWitness {a? = 0ℚ QP.≤? sum-law zero} _
    nonneg-sum (suc zero) = toWitness {a? = 0ℚ QP.≤? sum-law (suc zero)} _
    nonneg-sum (suc (suc zero)) = toWitness {a? = 0ℚ QP.≤? sum-law (suc (suc zero))} _
    nonneg-sum (suc (suc (suc zero))) = toWitness {a? = 0ℚ QP.≤? sum-law (suc (suc (suc zero)))} _
    nonneg-sum (suc (suc (suc (suc zero)))) = toWitness {a? = 0ℚ QP.≤? sum-law (suc (suc (suc (suc zero))))} _

-- Three independent blocks failing with probabilities 1/4, 1/2, 1/2.
-- Pr[no failure] = 3/16 and Pr[at most one] = 5/8; raising the first
-- success probability to 1 (moving 1/4 from failure to success) gives
-- 1/4 and 3/4.
module FailureCounts where
  open import Data.List.Base using (_∷_; [])
  open import Probability.FailureCount semiring using (exactly; atMost)

  blocks improved : Data.List.Base.List (ℚ Data.Product.Base.× ℚ)
  blocks = (+ 3 / 4 Data.Product.Base., + 1 / 4) ∷ (½ Data.Product.Base., ½) ∷ (½ Data.Product.Base., ½) ∷ []
  improved = (1ℚ Data.Product.Base., 0ℚ) ∷ (½ Data.Product.Base., ½) ∷ (½ Data.Product.Base., ½) ∷ []

  laws : (atMost blocks 0 ,′ atMost blocks 1 ,′ atMost improved 0 ,′ atMost improved 1)
       ≡ (+ 3 / 16 ,′ + 5 / 8 ,′ + 1 / 4 ,′ + 3 / 4)
  laws = refl

-- Shell identities at n = 5. For u = 11000 and |v| = 2, |u + v| is 0, 2 or
-- 4 for 1, 6 and 3 vectors v. Truncating length-5 vectors of weight 3 to the
-- first 3 coordinates gives weight 1, 2, 3 for 3, 6, 1 vectors.
module ShellIdentities where
  open import Data.List.Base as L using (upTo; _∷_; [])
  open import Probability.Shells using (_⊕_; sum-law; truncate)

  u : FW.Vector 5
  u = FW.cons true (FW.cons true (λ _ → false))

  convolution : L.map (λ w → countList (λ v → (weight v Data.Nat.Base.≡ᵇ 2) Data.Bool.Base.∧ (weight (u ⊕ v) Data.Nat.Base.≡ᵇ w)) (vectors 5)) (upTo 5)
              ≡ 1 ∷ 0 ∷ 6 ∷ 0 ∷ 3 ∷ []
  convolution = refl

  truncation : L.map (λ j → countList (λ e → (weight e Data.Nat.Base.≡ᵇ 3) Data.Bool.Base.∧ (weight (truncate {3} {2} e) Data.Nat.Base.≡ᵇ j)) (vectors 5)) (upTo 4)
             ≡ 0 ∷ 3 ∷ 6 ∷ 1 ∷ []
  truncation = refl

-- Words of length 6 starting with 0, with 2 ones, by number of descents:
-- C(2, j)·C(3, j) = 1, 6, 3.
module DescentCounts where
  open import Data.List.Base as L using (upTo; _∷_; [])
  open import Probability.Descents using (starting)

  by-descents : L.map (starting false 5 2) (upTo 3) ≡ 1 ∷ 6 ∷ 3 ∷ []
  by-descents = refl

-- Fibres of x ↦ x mod 2 on Fin 6: three preimages over each point, so
-- Σ_x g(x mod 2) = 3·(g 0 + g 1). Pairs over Fin 3 are 9 elements, and
-- the sum of the first coordinates is 3·(0 + 1 + 2).
module FiniteSums where
  open import Data.Nat.Base using (_+_; _*_)
  open import Data.Fin.Base using (toℕ)
  open import Data.Fin.Base as Fin using ()
  open import Data.Vec.Base using (_∷_; head)
  open import Data.List.Base as L using (_∷_; [])
  open import Probability.Finite using (fin; size; module Map) renaming (vectors to tuples; sum to Σ)

  half : Fin 6 → Fin 2
  half x = Fin.fromℕ< (Data.Nat.DivMod.m%n<n (toℕ x) 2)
    where import Data.Nat.DivMod

  open Map (fin 6) (fin 2) half using (fibre)

  fibres : (fibre zero ,′ fibre (suc zero)) ≡ (3 ,′ 3)
  fibres = refl

  pairs : (size (tuples (fin 3) 2) ,′ Σ (tuples (fin 3) 2) (λ v → toℕ (head v))) ≡ (9 ,′ 9)
  pairs = refl

-- Stochastic dominance on the chain C < S < E (correct, erased, error) with
-- costs 0, 1, 2. Errors-and-erasures decoding of a distance-d outer code
-- fails iff the total cost 2e + s reaches d; this is monotone in each
-- position, so replacing each position's law by a dominating one can only
-- raise the failure mass. Two positions, d = 2, laws (C, S, E) = (5, 3, 2)
-- and (4, 3, 3) out of 10: dominance from three threshold checks, failure
-- masses 45 and 60 out of 100.
module ErasureDominance where
  open import Data.Nat.Base using (_+_; _≤_; _≤ᵇ_; z≤n)
  open import Data.Bool.Base using (T; if_then_else_)
  open import Data.Unit.Base using (tt)
  open import Data.Empty using (⊥-elim)
  open import Data.Vec.Base using (Vec; []; _∷_)
  open import Data.Fin.Base as Fin using ()
  import Data.Fin.Properties as FP
  open import Data.Product.Base using (_,_)
  open import Relation.Binary.PropositionalEquality using (sym; subst)
  open import Probability.Finite using (fin; elements)
  open import Probability.Dominance (Fin._≤_ {3}) using (Dominated; mass; module Coordinates; module Chain)
  open Chain FP._≤?_ FP.≤-trans FP.≤-total using (thresholds; above)

  states = elements (fin 3)

  -- Total cost o + Σ toℕ, accumulated from the left.
  cost : ∀ {k} → ℕ → Vec (Fin 3) k → ℕ
  cost o [] = o
  cost o (x ∷ v) = cost (o + toℕ x) v

  fails : ∀ {k} → ℕ → ℕ → Vec (Fin 3) k → ℕ
  fails d o v = if d ≤ᵇ cost o v then 1 else 0

  open Coordinates states using (E⃗; MonotoneV)

  cost-mono : ∀ {k} {o o′} (v : Vec (Fin 3) k) → o ≤ o′ → cost o v ≤ cost o′ v
  cost-mono [] le = le
  cost-mono (x ∷ v) le = cost-mono v (NP.+-monoˡ-≤ (toℕ x) le)

  threshold : ∀ d {a b} → a ≤ b → (if d ≤ᵇ a then 1 else 0) ≤ (if d ≤ᵇ b then 1 else 0)
  threshold d {a} {b} le with d ≤ᵇ a in e | d ≤ᵇ b in e′
  ... | false | _ = z≤n
  ... | true | true = NP.≤-refl
  ... | true | false = ⊥-elim (subst T e′ (NP.≤⇒≤ᵇ (NP.≤-trans (NP.≤ᵇ⇒≤ d a (subst T (sym e) tt)) le)))

  monotone : ∀ {k} d o → MonotoneV {k} (fails d o)
  monotone {ℕ.zero} d o = tt
  monotone {ℕ.suc k} d o = (λ v x≤y → threshold d (cost-mono v (NP.+-monoʳ-≤ o x≤y))) , (λ x → monotone d (o + toℕ x))

  p p′ : Fin 3 → ℕ
  p zero = 5
  p (suc zero) = 3
  p (suc (suc zero)) = 2
  p′ zero = 4
  p′ (suc zero) = 3
  p′ (suc (suc zero)) = 3

  -- The three threshold checks 10 ≤ 10, 5 ≤ 6, 2 ≤ 3.
  checks : ∀ σ → T (mass states p (above σ) ≤ᵇ mass states p′ (above σ))
  checks zero = tt
  checks (suc zero) = tt
  checks (suc (suc zero)) = tt

  p′-dominates : Dominated states p p′
  p′-dominates = thresholds states {p} {p′} (λ σ → NP.≤ᵇ⇒≤ _ _ (checks σ))

  fail₂ : Vec (Fin 3) 2 → ℕ
  fail₂ = fails 2 0

  masses : (E⃗ (λ _ → p) fail₂ ,′ E⃗ (λ _ → p′) fail₂) ≡ (45 ,′ 60)
  masses = refl

  failure-dominated : E⃗ (λ _ → p) fail₂ ≤ E⃗ (λ _ → p′) fail₂
  failure-dominated = Coordinates.hybrid states (λ _ → p) (λ _ → p′) (λ _ → p′-dominates) fail₂ (monotone 2 0)

------------------------------------------------------------------------
-- The multivariate hypergeometric count (`Probability.Colours`): six
-- coordinates coloured 0,0,1,1,2,2; vectors with one 1 of each colour.
-- Both sides evaluate to 2·2·2 = 8.

module ColourExample where
  open import Data.Nat.Base using (ℕ)
  open import Probability.Colours using (Match; colours; prod)
  open import Probability.FixedWeight as FW using (vectors)

  paint : Fin 6 → Fin 3
  paint zero = zero
  paint (suc zero) = zero
  paint (suc (suc zero)) = suc zero
  paint (suc (suc (suc zero))) = suc zero
  paint (suc (suc (suc (suc _)))) = suc (suc zero)

  one-each : Fin 3 → ℕ
  one-each _ = 1

  by-enumeration : FW.count (Match paint one-each) (vectors 6) ≡ 8
  by-enumeration = refl

  by-formula : FW.count (Match paint one-each) (vectors 6) ≡ 8
  by-formula = colours paint one-each

------------------------------------------------------------------------
-- The joint law of two overlaps (`Probability.PairOverlap.pair-law`):
-- length 8, A = 11110000, B = 11001100, weight 4, both overlaps ≥ 2.
-- Enumeration and the triple sum both give 40.

module PairOverlapExample where
  open import Data.Nat.Base using (ℕ; _≤ᵇ_)
  open import Data.Bool.Base using (_∧_)
  open import Probability.FixedWeight as FW using (vectors; weight; common; upto)
  open import Probability.PairOverlap using (pair-law; term; module Regions)

  maskA maskB : FW.Vector 8
  maskA i = toℕ i ≤ᵇ 3
  maskB i = (toℕ i % 4) ≤ᵇ 1

  both : ℕ → ℕ → Bool
  both x y = (2 ≤ᵇ x) ∧ (2 ≤ᵇ y)

  by-enumeration : FW.count (λ v → (FW.weight v Data.Nat.Base.≡ᵇ 4) ∧ both (common maskA v) (common maskB v)) (vectors 8) ≡ 40
  by-enumeration = refl

  by-sum : upto (λ i → upto (λ j → upto (λ k → term maskA maskB 4 both i j k) (Regions.s₂ maskA maskB)) (Regions.s₁ maskA maskB)) (Regions.s₀ maskA maskB) ≡ 40
  by-sum = refl

  agree : FW.count (λ v → (FW.weight v Data.Nat.Base.≡ᵇ 4) ∧ both (common maskA v) (common maskB v)) (vectors 8) ≡ 40
  agree = Relation.Binary.PropositionalEquality.trans (pair-law maskA maskB 4 both) by-sum
    where import Relation.Binary.PropositionalEquality
