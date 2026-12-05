{-# OPTIONS --safe --without-K #-}
-- Rejection sampling of fixed-weight supports with finite fuel.
--
-- Draws d are uniform on Fin N and independent. A draw is accepted when
-- `acc d` holds and gives the value `res d : Fin M`. The sampler collects
-- distinct accepted values: a draw is used when it is accepted and its
-- value is new ("fresh"); otherwise it is skipped. It fills one support of
-- weight n, then the supports listed in `later` in turn (HQC key
-- generation fills y, then x, from one stream). With F draws it returns
-- the supports, or `nothing` if the draws run out.
--
-- Hypothesis (`Fibred k`): every set P of values has exactly k accepted
-- draws per element, #{d : acc d ∧ res d ∈ P} = k·|P|.
--
-- * `hits`: for every list of target supports of the right weights, the
--   number of draw sequences that produce it is `outcomes F i n later`,
--   which does not depend on the targets. So, conditional on success, the
--   output is uniform over all lists of supports with the given weights,
--   hence invariant under every permutation of positions (`uniform`,
--   `equivariant`).
-- * `misses`: the number of draw sequences that run out of fuel is
--   `exhausted F i n later` (exact).
-- * `geometric`: for one accepted value the exhaustion count is bad^F,
--   the geometric retry law.
--
-- Probabilities are counts divided by N^F (all draw sequences equally
-- likely); everything here is about natural-number counts.
module Probability.RejectionSampling where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Permutation using (Permutation′; _⟨$⟩ʳ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; is-nothing)
import Data.Maybe.Base as Maybe
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum)
open import Probability.FixedWeight using (Vector; weight; zeros; weight-cong; weight-permute)
open import Probability.Rearrangement using (sum-+)

------------------------------------------------------------------------
-- Counting.

ind : Bool → ℕ
ind b = if b then 1 else 0

eqF : ∀ {M} → Fin M → Fin M → Bool
eqF zero zero = true
eqF zero (suc _) = false
eqF (suc _) zero = false
eqF (suc y) (suc z) = eqF y z

-- Words of a fixed length: pointwise equality as a Boolean.
eqW : ∀ {M} → Vector M → Vector M → Bool
eqW {zero} u v = true
eqW {suc M} u v = (if u zero then v zero else not (v zero)) ∧ eqW (λ z → u (suc z)) (λ z → v (suc z))

empty : ∀ {M} → Vector M
empty _ = false

insert : ∀ {M} → Fin M → Vector M → Vector M
insert y u z = u z ∨ eqF y z

sum-weight : ∀ {N} (p : Vector N) → sum (λ d → ind (p d)) ≡ weight p
sum-weight {zero} p = refl
sum-weight {suc N} p = cong (ind (p zero) +_) (sum-weight (λ d → p (suc d)))

sum-scale : ∀ {N} (f : Fin N → ℕ) c → sum (λ d → f d * c) ≡ sum f * c
sum-scale {zero} f c = refl
sum-scale {suc N} f c = trans (cong (f zero * c +_) (sum-scale (λ d → f (suc d)) c)) (sym (NP.*-distribʳ-+ c (f zero) _))

sum-cong : ∀ {N} {f g : Fin N → ℕ} → (∀ d → f d ≡ g d) → sum f ≡ sum g
sum-cong {zero} eq = refl
sum-cong {suc N} eq = cong₂ _+_ (eq zero) (sum-cong (λ d → eq (suc d)))

weight-empty : ∀ {M} → weight (empty {M}) ≡ 0
weight-empty {zero} = refl
weight-empty {suc M} = weight-empty {M}

weight-zeros : ∀ {M} (v : Vector M) → weight v + zeros v ≡ M
weight-zeros {zero} v = refl
weight-zeros {suc M} v with v zero
... | true = cong suc (weight-zeros (λ z → v (suc z)))
... | false = trans (NP.+-suc _ _) (cong suc (weight-zeros (λ z → v (suc z))))

zeros-not : ∀ {M} (v : Vector M) → weight (λ z → not (v z)) ≡ zeros v
zeros-not {zero} v = refl
zeros-not {suc M} v with v zero
... | true = zeros-not (λ z → v (suc z))
... | false = cong suc (zeros-not (λ z → v (suc z)))

zeros-weight : ∀ {M} (v : Vector M) → zeros v ≡ M ∸ weight v
zeros-weight {M} v = sym (trans (cong (_∸ weight v) (sym (weight-zeros v))) (NP.m+n∸m≡n (weight v) (zeros v)))

-- Adding a new element increases the weight by one.
weight-insert : ∀ {M} (y : Fin M) (u : Vector M) → u y ≡ false → weight (insert y u) ≡ suc (weight u)
weight-insert {suc M} zero u uy rewrite uy =
  cong suc (weight-cong {u = λ z → u (suc z) ∨ false} (λ z → BP.∨-identityʳ (u (suc z))))
weight-insert {suc M} (suc y) u uy with u zero
... | true = cong suc (weight-insert y (λ z → u (suc z)) uy)
... | false = weight-insert y (λ z → u (suc z)) uy

-- Removing an element decreases the weight by one.
weight-remove : ∀ {M} (y : Fin M) (v : Vector M) → v y ≡ true → suc (weight (λ z → v z ∧ not (eqF y z))) ≡ weight v
weight-remove {suc M} zero v vy rewrite vy =
  cong suc (weight-cong {u = λ z → v (suc z) ∧ true} (λ z → BP.∧-identityʳ (v (suc z))))
weight-remove {suc M} (suc y) v vy with v zero
... | true = cong suc (weight-remove y (λ z → v (suc z)) vy)
... | false = weight-remove y (λ z → v (suc z)) vy

weight-zero : ∀ {M} (v : Vector M) → weight v ≡ 0 → ∀ z → v z ≡ false
weight-zero {suc M} v w zero with v zero
weight-zero {suc M} v w zero | false = refl
weight-zero {suc M} v w (suc z) with v zero
weight-zero {suc M} v w (suc z) | false = weight-zero (λ z → v (suc z)) w z

eqF-self : ∀ {M} (y : Fin M) → eqF y y ≡ true
eqF-self zero = refl
eqF-self (suc y) = eqF-self y

eqF-sound : ∀ {M} (y z : Fin M) → eqF y z ≡ true → y ≡ z
eqF-sound zero zero _ = refl
eqF-sound (suc y) (suc z) e = cong suc (eqF-sound y z e)

eqW-same : ∀ {M} (u v : Vector M) → (∀ z → u z ≡ v z) → eqW u v ≡ true
eqW-same {zero} u v eq = refl
eqW-same {suc M} u v eq rewrite eq zero with v zero
... | true = eqW-same (λ z → u (suc z)) (λ z → v (suc z)) (λ z → eq (suc z))
... | false = eqW-same (λ z → u (suc z)) (λ z → v (suc z)) (λ z → eq (suc z))

eqW-differ : ∀ {M} (u v : Vector M) z → u z ≡ true → v z ≡ false → eqW u v ≡ false
eqW-differ {suc M} u v zero uz vz rewrite uz | vz = refl
eqW-differ {suc M} u v (suc z) uz vz
  rewrite eqW-differ (λ z → u (suc z)) (λ z → v (suc z)) z uz vz = BP.∧-zeroʳ _

------------------------------------------------------------------------
-- Sums over draw sequences.

module Draws (N : ℕ) where

  ΣV : ∀ F → (Vec (Fin N) F → ℕ) → ℕ
  ΣV zero h = h []
  ΣV (suc F) h = sum (λ d → ΣV F (λ ws → h (d ∷ ws)))

  ΣV-cong : ∀ F {g h : Vec (Fin N) F → ℕ} → (∀ ws → g ws ≡ h ws) → ΣV F g ≡ ΣV F h
  ΣV-cong zero eq = eq []
  ΣV-cong (suc F) eq = sum-cong (λ d → ΣV-cong F (λ ws → eq (d ∷ ws)))

  sum-mono : ∀ {N′} {f g : Fin N′ → ℕ} → (∀ d → f d ≤ g d) → sum f ≤ sum g
  sum-mono {zero} le = z≤n
  sum-mono {suc N′} le = NP.+-mono-≤ (le zero) (sum-mono (λ d → le (suc d)))

  ΣV-mono : ∀ F {g h : Vec (Fin N) F → ℕ} → (∀ ws → g ws ≤ h ws) → ΣV F g ≤ ΣV F h
  ΣV-mono zero le = le []
  ΣV-mono (suc F) le = sum-mono (λ d → ΣV-mono F (λ ws → le (d ∷ ws)))

  sum-const : ∀ {N′} c → sum {N′} (λ _ → c) ≡ N′ * c
  sum-const {zero} c = refl
  sum-const {suc N′} c = cong (c +_) (sum-const {N′} c)

  ΣV-const : ∀ F c → ΣV F (λ _ → c) ≡ N ^ F * c
  ΣV-const zero c = sym (NP.+-identityʳ c)
  ΣV-const (suc F) c = trans (sum-cong {N} {λ _ → ΣV F (λ _ → c)} {λ _ → N ^ F * c} (λ _ → ΣV-const F c)) (trans (sum-const {N} (N ^ F * c)) (sym (NP.*-assoc N (N ^ F) c)))

------------------------------------------------------------------------
-- Counts.

-- Exact counts, as functions of the parameters only.
module Counts (N M k : ℕ) where

  -- With i values present: good i draws give a new value, bad i do not.
  good bad : ℕ → ℕ
  good i = k * (M ∸ i)
  bad i = N ∸ good i

  outcomes : ℕ → ℕ → ℕ → List ℕ → ℕ
  outcomes F i zero [] = N ^ F
  outcomes F i zero (m ∷ ms) = outcomes F 0 m ms
  outcomes zero i (suc n) ms = 0
  outcomes (suc F) i (suc n) ms = bad i * outcomes F i (suc n) ms + suc n * k * outcomes F (suc i) n ms

  exhausted : ℕ → ℕ → ℕ → List ℕ → ℕ
  exhausted F i zero [] = 0
  exhausted F i zero (m ∷ ms) = exhausted F 0 m ms
  exhausted zero i (suc n) ms = 1
  exhausted (suc F) i (suc n) ms = bad i * exhausted F i (suc n) ms + good i * exhausted F (suc i) n ms

------------------------------------------------------------------------
-- The sampler.

module Sampler {N M : ℕ} (acc : Fin N → Bool) (res : Fin N → Fin M) where

  open Draws N public

  fresh : Vector M → Fin N → Bool
  fresh used d = acc d ∧ not (used (res d))

  -- run F used n later ws: the current support `used` still needs n new
  -- values; then the supports of weights `later` are sampled in turn.
  run : ∀ F → Vector M → ℕ → List ℕ → Vec (Fin N) F → Maybe (List (Vector M))
  run F used zero [] ws = just (used ∷ [])
  run F used zero (m ∷ ms) ws = Maybe.map (used ∷_) (run F empty m ms ws)
  run zero used (suc n) ms [] = nothing
  run (suc F) used (suc n) ms (d ∷ ws) =
    if fresh used d then run F (insert (res d) used) n ms ws else run F used (suc n) ms ws

  eqL : List (Vector M) → List (Vector M) → Bool
  eqL [] [] = true
  eqL (W ∷ Ws) (U ∷ Us) = eqW W U ∧ eqL Ws Us
  eqL _ _ = false

  match : Maybe (List (Vector M)) → List (Vector M) → Bool
  match nothing Us = false
  match (just Ws) Us = eqL Ws Us

  match-map : ∀ W r U Us → match (Maybe.map (W ∷_) r) (U ∷ Us) ≡ eqW W U ∧ match r Us
  match-map W nothing U Us = sym (BP.∧-zeroʳ (eqW W U))
  match-map W (just Ws) U Us = refl

  nothing-map : ∀ (W : Vector M) (r : Maybe (List (Vector M))) → is-nothing (Maybe.map (W ∷_) r) ≡ is-nothing r
  nothing-map W nothing = refl
  nothing-map W (just _) = refl

  -- Target supports: the current one contains `used` and lacks n of its
  -- elements; the later ones have the weights listed.
  Later : List ℕ → List (Vector M) → Set
  Later [] [] = ⊤
  Later (m ∷ ms) (U ∷ Us) = weight U ≡ m × Later ms Us
  Later _ _ = ⊥

  rest : Vector M → Vector M → ℕ
  rest used U = weight (λ z → U z ∧ not (used z))

  Valid : Vector M → ℕ → List ℕ → List (Vector M) → Set
  Valid used n ms [] = ⊥
  Valid used n ms (U ∷ Us) = (∀ z → used z ≡ true → U z ≡ true) × rest used U ≡ n × Later ms Us

  -- A value outside the current target is never removed again.
  mismatch : ∀ F used n ms U Us z → used z ≡ true → U z ≡ false →
    ∀ ws → match (run F used n ms ws) (U ∷ Us) ≡ false
  mismatch F used zero [] U Us z uz Uz ws rewrite eqW-differ used U z uz Uz = refl
  mismatch F used zero (m ∷ ms) U Us z uz Uz ws
    rewrite match-map used (run F empty m ms ws) U Us | eqW-differ used U z uz Uz = refl
  mismatch zero used (suc n) ms U Us z uz Uz [] = refl
  mismatch (suc F) used (suc n) ms U Us z uz Uz (d ∷ ws) with fresh used d
  ... | true = mismatch F (insert (res d) used) n ms U Us z (cong (_∨ eqF (res d) z) uz) Uz ws
  ... | false = mismatch F used (suc n) ms U Us z uz Uz ws

  Fibred : ℕ → Set
  Fibred k = ∀ (P : Vector M) → weight (λ d → acc d ∧ P (res d)) ≡ k * weight P

  module _ {k : ℕ} (fibred : Fibred k) where
    open Counts N M k public

    private
      split₂ : ∀ (p q : Vector N) a b →
        sum (λ d → ind (p d) * a + ind (q d) * b) ≡ weight p * a + weight q * b
      split₂ p q a b = trans (sum-+ (λ d → ind (p d) * a) (λ d → ind (q d) * b))
        (cong₂ _+_ (trans (sum-scale (λ d → ind (p d)) a) (cong (_* a) (sum-weight p)))
                   (trans (sum-scale (λ d → ind (q d)) b) (cong (_* b) (sum-weight q))))

      split : ∀ (p : Vector N) a b →
        sum (λ d → ind (p d) * a + ind (not (p d)) * b) ≡ weight p * a + zeros p * b
      split p a b = trans (sum-+ (λ d → ind (p d) * a) (λ d → ind (not (p d)) * b))
        (cong₂ _+_ (trans (sum-scale (λ d → ind (p d)) a) (cong (_* a) (sum-weight p)))
                   (trans (sum-scale (λ d → ind (not (p d))) b) (cong (_* b) (trans (sum-weight (λ d → not (p d))) (zeros-not p)))))

      fresh-count : ∀ used → weight (fresh used) ≡ good (weight used)
      fresh-count used = trans (fibred (λ y → not (used y))) (cong (k *_) (trans (zeros-not used) (zeros-weight used)))

      stale-count : ∀ used → zeros (fresh used) ≡ bad (weight used)
      stale-count used = trans (zeros-weight (fresh used)) (cong (N ∸_) (fresh-count used))

      one : ∀ a → a ≡ 1 * a + 0 * 0
      one a = sym (trans (NP.+-identityʳ _) (NP.*-identityˡ a))

    misses : ∀ F used n ms →
      ΣV F (λ ws → ind (is-nothing (run F used n ms ws))) ≡ exhausted F (weight used) n ms
    misses F used zero [] = trans (ΣV-const F 0) (NP.*-zeroʳ (N ^ F))
    misses F used zero (m ∷ ms) =
      trans (ΣV-cong F (λ ws → cong ind (nothing-map used (run F empty m ms ws))))
            (subst (λ i → ΣV F (λ ws → ind (is-nothing (run F empty m ms ws))) ≡ exhausted F i m ms)
                   (weight-empty {M}) (misses F empty m ms))
    misses zero used (suc n) ms = refl
    misses (suc F) used (suc n) ms = trans (sum-cong step) (trans (split (fresh used) _ _)
      (trans (cong₂ (λ a b → a * exhausted F (suc (weight used)) n ms + b * exhausted F (weight used) (suc n) ms)
                    (fresh-count used) (stale-count used))
             (NP.+-comm (good (weight used) * exhausted F (suc (weight used)) n ms) (bad (weight used) * exhausted F (weight used) (suc n) ms))))
      where
      step : ∀ d → ΣV F (λ ws → ind (is-nothing (run (suc F) used (suc n) ms (d ∷ ws)))) ≡
        ind (fresh used d) * exhausted F (suc (weight used)) n ms + ind (not (fresh used d)) * exhausted F (weight used) (suc n) ms
      step d with fresh used d in fr
      ... | true = trans (misses F (insert (res d) used) n ms)
                         (trans (cong (λ i → exhausted F i n ms) (weight-insert (res d) used (stale fr))) (one _))
        where
        stale : ∀ {a u} → a ∧ not u ≡ true → u ≡ false
        stale {true} {false} _ = refl
      ... | false = trans (misses F used (suc n) ms) (sym (NP.+-identityʳ _))

    hits : ∀ F used n ms Us → Valid used n ms Us →
      ΣV F (λ ws → ind (match (run F used n ms ws) Us)) ≡ outcomes F (weight used) n ms
    hits F used zero [] (U ∷ []) (sub , r , _) =
      trans (ΣV-cong F (λ _ → cong (λ b → ind (b ∧ true)) (eqW-same used U same))) (trans (ΣV-const F 1) (NP.*-identityʳ _))
      where
      same : ∀ z → used z ≡ U z
      same z with used z in uz | U z in Uz
      ... | true | _ = sym (trans (sym Uz) (sub z uz))
      ... | false | false = refl
      ... | false | true = ⊥-elim (absurd (weight-zero _ r z))
        where
        absurd : U z ∧ not (used z) ≡ false → ⊥
        absurd e rewrite Uz | uz with e
        ... | ()
    hits F used zero (m ∷ ms) (U ∷ U′ ∷ Us) (sub , r , w , later) =
      trans (ΣV-cong F (λ ws → cong ind (trans (match-map used (run F empty m ms ws) U (U′ ∷ Us))
                                              (cong (_∧ match (run F empty m ms ws) (U′ ∷ Us)) (eqW-same used U same)))))
            (subst (λ i → ΣV F (λ ws → ind (match (run F empty m ms ws) (U′ ∷ Us))) ≡ outcomes F i m ms)
                   (weight-empty {M}) (hits F empty m ms (U′ ∷ Us) ((λ _ ()) , trans (weight-cong (λ z → BP.∧-identityʳ (U′ z))) w , later)))
      where
      same : ∀ z → used z ≡ U z
      same z with used z in uz | U z in Uz
      ... | true | _ = sym (trans (sym Uz) (sub z uz))
      ... | false | false = refl
      ... | false | true = ⊥-elim (absurd (weight-zero _ r z))
        where
        absurd : U z ∧ not (used z) ≡ false → ⊥
        absurd e rewrite Uz | uz with e
        ... | ()
    hits zero used (suc n) ms Us v = refl
    hits (suc F) used (suc n) ms (U ∷ Us) (sub , r , later) = trans (sum-cong step)
      (trans (split₂ chosen (λ d → not (fresh used d)) A B)
      (trans (cong₂ (λ a b → a * A + b * B) chosen-count (trans (zeros-not (fresh used)) (stale-count used)))
             (trans (NP.+-comm (k * suc n * A) (bad (weight used) * B)) (cong (bad (weight used) * B +_) (cong (_* A) (NP.*-comm k (suc n)))))))
      where
      A = outcomes F (suc (weight used)) n ms
      B = outcomes F (weight used) (suc n) ms

      chosen : Vector N
      chosen d = fresh used d ∧ U (res d)

      chosen-count : weight chosen ≡ k * suc n
      chosen-count = trans (weight-cong (λ d → BP.∧-assoc (acc d) (not (used (res d))) (U (res d))))
        (trans (fibred (λ y → not (used y) ∧ U y)) (cong (k *_) (trans (weight-cong (λ y → BP.∧-comm (not (used y)) (U y))) r)))

      valid : ∀ y → used y ≡ false → U y ≡ true → Valid (insert y used) n ms (U ∷ Us)
      valid y uy Uy = sub′ , NP.suc-injective (trans (cong suc (weight-cong (λ z → law (U z) (used z) (eqF y z))))
                          (trans (weight-remove y (λ z → U z ∧ not (used z)) vy) r′)) , later
        where
        vy : U y ∧ not (used y) ≡ true
        vy rewrite Uy | uy = refl
        law : ∀ a b c → a ∧ not (b ∨ c) ≡ (a ∧ not b) ∧ not c
        law false b c = refl
        law true true c = refl
        law true false c = refl
        r′ : weight (λ z → U z ∧ not (used z)) ≡ suc n
        r′ = r
        sub′ : ∀ z → insert y used z ≡ true → U z ≡ true
        sub′ z h with used z in uz
        ... | true = sub z uz
        ... | false rewrite eqF-sound y z h = Uy

      zero-sum : ∀ {F′} (h : Vec (Fin N) F′ → Bool) → (∀ ws → h ws ≡ false) → ΣV F′ (λ ws → ind (h ws)) ≡ 0
      zero-sum {F′} h z = trans (ΣV-cong F′ (λ ws → cong ind (z ws))) (trans (ΣV-const F′ 0) (NP.*-zeroʳ (N ^ F′)))

      step : ∀ d → ΣV F (λ ws → ind (match (run (suc F) used (suc n) ms (d ∷ ws)) (U ∷ Us))) ≡
        ind (fresh used d ∧ U (res d)) * A + ind (not (fresh used d)) * B
      step d with fresh used d in fr
      ... | false = trans (hits F used (suc n) ms (U ∷ Us) (sub , r , later)) (sym (NP.+-identityʳ B))
      ... | true with U (res d) in Uy
      ...   | true = trans (hits F (insert (res d) used) n ms (U ∷ Us) (valid (res d) uy Uy))
                           (trans (cong (λ i → outcomes F i n ms) (weight-insert (res d) used uy)) (one A))
        where
        stale : ∀ {a u} → a ∧ not u ≡ true → u ≡ false
        stale {true} {false} _ = refl
        uy = stale fr
      ...   | false = zero-sum _ (mismatch F (insert (res d) used) n ms U Us (res d)
                        (trans (cong (used (res d) ∨_) (eqF-self (res d))) (BP.∨-zeroʳ _)) Uy)

    -- Count of draw sequences producing the targets Us.
    produced : ∀ F n ms (Us : List (Vector M)) → ℕ
    produced F n ms Us = ΣV F (λ ws → ind (match (run F empty n ms ws) Us))

    targets : ∀ n ms U Us → weight U ≡ n → Later ms Us → Valid empty n ms (U ∷ Us)
    targets n ms U Us w later = (λ _ ()) , trans (weight-cong (λ z → BP.∧-identityʳ (U z))) w , later

    -- Uniformity on success: every list of supports with the required
    -- weights is produced by the same number of draw sequences.
    uniform : ∀ F n ms U Us → weight U ≡ n → Later ms Us → produced F n ms (U ∷ Us) ≡ outcomes F 0 n ms
    uniform F n ms U Us w later = trans (hits F empty n ms (U ∷ Us) (targets n ms U Us w later))
                                        (cong (λ i → outcomes F i n ms) (weight-empty {M}))

    permute : Permutation′ M → Vector M → Vector M
    permute π U z = U (π ⟨$⟩ʳ z)

    later-permute : ∀ π ms Us → Later ms Us → Later ms (Data.List.Base.map (permute π) Us)
    later-permute π [] [] _ = tt
    later-permute π (m ∷ ms) (U ∷ Us) (w , l) = trans (weight-permute π U) w , later-permute π ms Us l

    -- Equivariance: relabelling the positions by any permutation leaves the
    -- law of the output unchanged.
    equivariant : ∀ π F n ms U Us → weight U ≡ n → Later ms Us →
      produced F n ms (Data.List.Base.map (permute π) (U ∷ Us)) ≡ produced F n ms (U ∷ Us)
    equivariant π F n ms U Us w later =
      trans (uniform F n ms (permute π U) (Data.List.Base.map (permute π) Us) (trans (weight-permute π U) w) (later-permute π ms Us later))
            (sym (uniform F n ms U Us w later))

    -- One accepted value: the exhaustion count is the geometric law bad^F.
    geometric : ∀ F i → exhausted F i 1 [] ≡ bad i ^ F
    geometric zero i = refl
    geometric (suc F) i = trans (cong₂ _+_ (cong (bad i *_) (geometric F i)) (NP.*-zeroʳ (good i))) (NP.+-identityʳ _)
