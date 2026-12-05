{-# OPTIONS --safe --without-K #-}
-- Joint inclusion on the slice and raw moments of hypergraph counts.
--
-- `sub T v` tests T ⊆ v. Containment of several sets is containment of
-- their union (`sub-∨`), and the containment test agrees with the overlap
-- event of `FixedWeight` (`sub-common`). Hence
--   #{|v| = w : T₁, …, T_r ⊆ v} = C(n − |⋃Tⱼ|, w − |⋃Tⱼ|)  (|⋃Tⱼ| ≤ w)
-- (`joint-inclusion`), and for H(v) = Σ_{e∈I} c_e·[V_e ⊆ v],
--   Σ_{|v|=w} H(v)^r = Σ_{t ∈ I^r} (Π_j c_{t_j})·#{|v| = w : ⋃_j V_{t_j} ⊆ v}
-- (`hypergraph-moment`), with repeated edges allowed. The expansion of the
-- r-th power over ordered r-tuples is `power-tuples` (cf. OpenAI
-- `OAI.LiftTheory.SquareDifference.sum_pow_tuples`, RationalLift.lean).
-- No independence is used; the kernel is exact for the uniform slice.
module Probability.JointInclusion where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _∸_; _≤_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; map; concatMap; foldr)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (Vector; weight; common; vectors; count; count-cong; Event; choose; tail; total; total-cong)
open import Probability.SliceMoments using (inside)

sub : ∀ {n} → Vector n → Vector n → Bool
sub {zero} T v = true
sub {suc n} T v = (not (T zero) ∨ v zero) ∧ sub (tail T) (tail v)

_∪_ : ∀ {n} → Vector n → Vector n → Vector n
(T ∪ U) i = T i ∨ U i

∅ : ∀ {n} → Vector n
∅ i = false

sub-∨ : ∀ {n} (T U v : Vector n) → sub (T ∪ U) v ≡ (sub T v ∧ sub U v)
sub-∨ {zero} T U v = refl
sub-∨ {suc n} T U v with T zero | U zero | v zero
... | true  | true  | true  = sub-∨ (tail T) (tail U) (tail v)
... | true  | false | true  = sub-∨ (tail T) (tail U) (tail v)
... | false | true  | true  = sub-∨ (tail T) (tail U) (tail v)
... | false | false | true  = sub-∨ (tail T) (tail U) (tail v)
... | true  | _     | false = refl
... | false | true  | false = sym (BP.∧-zeroʳ _)
... | false | false | false = sub-∨ (tail T) (tail U) (tail v)

sub-∅ : ∀ {n} (v : Vector n) → sub ∅ v ≡ true
sub-∅ {zero} v = refl
sub-∅ {suc n} v = sub-∅ (tail v)

-- T ⊆ v iff |T ∧ v| = |T|.
sub-common : ∀ {n} (T v : Vector n) → (common T v ≡ᵇ weight T) ≡ sub T v
sub-common {zero} T v = refl
sub-common {suc n} T v with T zero | v zero
... | true  | true  = sub-common (tail T) (tail v)
... | false | true  = sub-common (tail T) (tail v)
... | false | false = sub-common (tail T) (tail v)
... | true  | false = trans (lt (common (tail T) (tail v)) (weight (tail T)) (common≤ (tail T) (tail v))) refl
  where
  common≤ : ∀ {m} (A u : Vector m) → common A u ≤ weight A
  common≤ {zero} A u = Data.Nat.Base.z≤n
    where import Data.Nat.Base
  common≤ {suc m} A u with A zero | u zero
  ... | true | true = Data.Nat.Base.s≤s (common≤ (tail A) (tail u))
    where import Data.Nat.Base
  ... | true | false = NP.m≤n⇒m≤1+n (common≤ (tail A) (tail u))
  ... | false | _ = common≤ (tail A) (tail u)
  lt : ∀ a b → a ≤ b → (a ≡ᵇ suc b) ≡ false
  lt zero b _ = refl
  lt (suc a) (suc b) (Data.Nat.Base.s≤s le) = lt a b le
    where import Data.Nat.Base
  lt (suc a) zero ()

⋃ : ∀ {n} → List (Vector n) → Vector n
⋃ = foldr _∪_ ∅

all-sub : ∀ {n} → List (Vector n) → Vector n → Bool
all-sub Ts v = foldr (λ T b → sub T v ∧ b) true Ts

sub-⋃ : ∀ {n} (Ts : List (Vector n)) v → sub (⋃ Ts) v ≡ all-sub Ts v
sub-⋃ [] v = sub-∅ v
sub-⋃ (T ∷ Ts) v = trans (sub-∨ T (⋃ Ts) v) (cong (sub T v ∧_) (sub-⋃ Ts v))

joint-inclusion : ∀ {n} (Ts : List (Vector n)) w → weight (⋃ Ts) ≤ w →
  count (λ v → (weight v ≡ᵇ w) ∧ all-sub Ts v) (vectors n) ≡ choose (n ∸ weight (⋃ Ts)) (w ∸ weight (⋃ Ts))
joint-inclusion {n} Ts w le = trans
  (count-cong (λ v → cong ((weight v ≡ᵇ w) ∧_) (trans (sym (sub-⋃ Ts v)) (sym (sub-common (⋃ Ts) v)))) (vectors n))
  (inside (⋃ Ts) w le)

------------------------------------------------------------------------
-- Raw moments.

tuples : ∀ {A : Set} → ℕ → List A → List (List A)
tuples zero I = [] ∷ []
tuples (suc r) I = concatMap (λ e → map (e ∷_) (tuples r I)) I

product : List ℕ → ℕ
product = foldr _*_ 1

open import Probability.Finite using (total-concatMap; total-swap; total-scaleʳ)
open import Probability.ListTotals using (total-map; total-scale)

-- (Σ_{e∈I} f e)^r = Σ_{t ∈ I^r} Π_j f(t_j).
power-tuples : ∀ {A : Set} (f : A → ℕ) I r → total f I ^ r ≡ total (λ t → product (map f t)) (tuples r I)
power-tuples f I zero = refl
power-tuples f I (suc r) = begin
  total f I * total f I ^ r
    ≡⟨ cong (total f I *_) (power-tuples f I r) ⟩
  total f I * total P (tuples r I)
    ≡⟨ sym (total-scaleʳ (total P (tuples r I)) f I) ⟩
  total (λ e → f e * total P (tuples r I)) I
    ≡⟨ total-cong (λ e → trans (sym (total-scale (f e) P (tuples r I))) (sym (total-map P (e ∷_) (tuples r I)))) I ⟩
  total (λ e → total P (map (e ∷_) (tuples r I))) I
    ≡⟨ sym (total-concatMap P (λ e → map (e ∷_) (tuples r I)) I) ⟩
  total P (tuples (suc r) I) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  import Relation.Binary.PropositionalEquality
  P = λ t → product (map f t)

module Moment {n : ℕ} {E : Set} (c : E → ℕ) (V : E → Vector n) where
  ind : Bool → ℕ
  ind b = if b then 1 else 0

  -- H(v) = Σ_{e∈I} c_e·[V_e ⊆ v].
  H : List E → Vector n → ℕ
  H I v = total (λ e → c e * ind (sub (V e) v)) I

  private
    ind-∧ : ∀ a b → ind (a ∧ b) ≡ ind a * ind b
    ind-∧ true b = sym (NP.+-identityʳ (ind b))
    ind-∧ false b = refl
    factor : ∀ (t : List E) v → product (map (λ e → c e * ind (sub (V e) v)) t) ≡ product (map c t) * ind (all-sub (map V t) v)
    factor [] v = refl
    factor (e ∷ t) v = trans (cong (c e * ind (sub (V e) v) *_) (factor t v))
      (trans (swap (c e) (ind (sub (V e) v)) (product (map c t)) (ind (all-sub (map V t) v)))
        (cong (c e * product (map c t) *_) (sym (ind-∧ (sub (V e) v) (all-sub (map V t) v)))))
      where
      swap : ∀ a b p q → a * b * (p * q) ≡ a * p * (b * q)
      swap = Data.Nat.Tactic.RingSolver.solve-∀
        where import Data.Nat.Tactic.RingSolver
    gate-∧ : ∀ g a → (if g then a else 0) ≡ ind g * a
    gate-∧ true a = sym (NP.+-identityʳ a)
    gate-∧ false a = refl

  -- Σ_{|v|=w} H(v)^r = Σ_t (Π_j c_{t_j})·#{|v| = w : V_{t_1}, …, V_{t_r} ⊆ v}.
  hypergraph-moment : ∀ I r w →
    total (λ v → if weight v ≡ᵇ w then H I v ^ r else 0) (vectors n)
      ≡ total (λ t → product (map c t) * count (λ v → (weight v ≡ᵇ w) ∧ all-sub (map V t) v) (vectors n)) (tuples r I)
  hypergraph-moment I r w = begin
    total (λ v → if weight v ≡ᵇ w then H I v ^ r else 0) (vectors n)
      ≡⟨ total-cong (λ v → trans (gate-∧ (weight v ≡ᵇ w) (H I v ^ r)) (cong (ind (weight v ≡ᵇ w) *_) (power-tuples _ I r))) (vectors n) ⟩
    total (λ v → ind (weight v ≡ᵇ w) * total (λ t → product (map (λ e → c e * ind (sub (V e) v)) t)) (tuples r I)) (vectors n)
      ≡⟨ total-cong (λ v → trans (sym (total-scale (ind (weight v ≡ᵇ w)) _ (tuples r I)))
           (total-cong (λ t → trans (cong (ind (weight v ≡ᵇ w) *_) (factor t v)) (re (ind (weight v ≡ᵇ w)) (product (map c t)) (ind (all-sub (map V t) v))
             ⟨ trans ⟩ cong (product (map c t) *_) (sym (ind-∧ (weight v ≡ᵇ w) (all-sub (map V t) v))))) (tuples r I))) (vectors n) ⟩
    total (λ v → total (λ t → product (map c t) * ind ((weight v ≡ᵇ w) ∧ all-sub (map V t) v)) (tuples r I)) (vectors n)
      ≡⟨ total-swap _ (vectors n) (tuples r I) ⟩
    total (λ t → total (λ v → product (map c t) * ind ((weight v ≡ᵇ w) ∧ all-sub (map V t) v)) (vectors n)) (tuples r I)
      ≡⟨ total-cong (λ t → trans (total-scale (product (map c t)) _ (vectors n))
           (cong (product (map c t) *_) (sym (Probability.FixedWeight.count-total _ (vectors n))))) (tuples r I) ⟩
    total (λ t → product (map c t) * count (λ v → (weight v ≡ᵇ w) ∧ all-sub (map V t) v) (vectors n)) (tuples r I) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    import Probability.FixedWeight
    open import Function.Base using (_⟨_⟩_)
    re : ∀ g p a → g * (p * a) ≡ p * (g * a)
    re = Data.Nat.Tactic.RingSolver.solve-∀
      where import Data.Nat.Tactic.RingSolver

-- Example: the 5-cycle's edges {i, i+1} on 5 points, w = 3, r = 2.
-- Σ_{|v|=3} (#edges in v)² = 5·2² + 5·1² = 25 (five runs of three
-- consecutive points, five other 3-sets), matching the expansion over the
-- 25 ordered edge pairs.
private
  edge : ℕ → Vector 5
  edge k i = (Data.Fin.Base.toℕ i ≡ᵇ k) ∨ (Data.Fin.Base.toℕ i ≡ᵇ Data.Nat.Base._%_ (suc k) 5)
    where import Data.Fin.Base; import Data.Nat.Base
  open Moment (λ _ → 1) edge
  cycle : List ℕ
  cycle = 0 ∷ 1 ∷ 2 ∷ 3 ∷ 4 ∷ []
  direct : total (λ v → if weight v ≡ᵇ 3 then H cycle v ^ 2 else 0) (vectors 5) ≡ 25
  direct = refl
  expanded : total (λ t → product (map (λ _ → 1) t) * count (λ v → (weight v ≡ᵇ 3) ∧ all-sub (map edge t) v) (vectors 5)) (tuples 2 cycle) ≡ 25
  expanded = refl

------------------------------------------------------------------------
-- Conditional slice law.
--
-- Fix a set W of coordinates and a pattern P ⊆ W. The weight-(|P| + k)
-- vectors agreeing with P on W are counted by C(n − |W|, k)
-- (`pattern-count`): conditioned on its restriction to W, a uniform
-- fixed-weight vector is uniform of weight k on the complement of W.
-- This is the true conditional law that replaces independent resampling
-- in moment recursions (cf. OpenAI `square_moment_step`).

agree : ∀ {n} → Vector n → Vector n → Vector n → Bool
agree {zero} W P v = true
agree {suc n} W P v = (if W zero then (if P zero then v zero else not (v zero)) else true) ∧ agree (tail W) (tail P) (tail v)

outside : ∀ {n} → Vector n → ℕ
outside {zero} W = 0
outside {suc n} W = (if W zero then 0 else 1) + outside (tail W)

private
  open import Data.Empty using (⊥-elim)
  open import Data.Nat.Base using (s≤s; z≤n)

  -- A vector agreeing with P on W ⊇ P has at least |P| ones.
  agree-weight : ∀ {n} (W P v : Vector n) → sub P W ≡ true → agree W P v ≡ true → weight P ≤ weight v
  agree-weight {zero} W P v s a = z≤n
  agree-weight {suc n} W P v s a with W zero | P zero | v zero
  ... | true  | true  | true  = s≤s (agree-weight (tail W) (tail P) (tail v) s a)
  ... | true  | false | false = agree-weight (tail W) (tail P) (tail v) s a
  ... | false | false | true  = NP.m≤n⇒m≤1+n (agree-weight (tail W) (tail P) (tail v) s a)
  ... | false | false | false = agree-weight (tail W) (tail P) (tail v) s a
  ... | true  | true  | false = ⊥-elim (f≢t a)
    where f≢t : false ≡ true → Data.Empty.⊥
          f≢t ()
          import Data.Empty
  ... | true  | false | true  = ⊥-elim (f≢t a)
    where f≢t : false ≡ true → Data.Empty.⊥
          f≢t ()
          import Data.Empty
  ... | false | true  | _     = ⊥-elim (f≢t s)
    where f≢t : false ≡ true → Data.Empty.⊥
          f≢t ()
          import Data.Empty

  never : ∀ {A : Set} (xs : List A) → count (λ _ → false) xs ≡ 0
  never [] = refl
  never (_ ∷ xs) = never xs

  ≡ᵇ-false : ∀ a b → b ≤ a → (suc a ≡ᵇ b) ≡ false
  ≡ᵇ-false a zero _ = refl
  ≡ᵇ-false (suc a) (suc b) (s≤s le) = ≡ᵇ-false a b le

open import Probability.FixedWeight using (count-++; count-map; cons)

pattern-count : ∀ {n} (W P : Vector n) → sub P W ≡ true → ∀ k →
  count (λ v → (weight v ≡ᵇ weight P + k) ∧ agree W P v) (vectors n) ≡ choose (outside W) k
pattern-count {zero} W P s zero = refl
pattern-count {zero} W P s (suc k) = refl
pattern-count {suc n} W P s k =
  trans (count-++ p (map (cons false) vs) (map (cons true) vs))
    (trans (cong₂ _+_ (count-map p (cons false) vs) (count-map p (cons true) vs)) (cases (W zero) (P zero) k refl refl s))
  where
  vs = vectors n
  W′ = tail W
  P′ = tail P
  p = λ v → (weight v ≡ᵇ weight P + k) ∧ agree W P v
  q : ℕ → Vector (suc n) → Bool
  q k v = (weight v ≡ᵇ weight P + k) ∧ agree W P v
  cases : ∀ a b k → W zero ≡ a → P zero ≡ b → sub P W ≡ true →
    count (λ v → q k (cons false v)) vs + count (λ v → q k (cons true v)) vs ≡ choose (outside W) k
  cases true true k wa pb s rewrite wa | pb =
    trans (cong₂ _+_ (trans (count-cong (λ v → BP.∧-zeroʳ _) vs) (never vs)) (pattern-count W′ P′ s k)) refl
  cases true false k wa pb s rewrite wa | pb =
    trans (cong₂ _+_ (pattern-count W′ P′ s k) (trans (count-cong (λ v → BP.∧-zeroʳ _) vs) (never vs))) (NP.+-identityʳ _)
  cases false true k wa pb s rewrite wa | pb = ⊥-elim (f≢t s)
    where f≢t : false ≡ true → Data.Empty.⊥
          f≢t ()
          import Data.Empty
  cases false false zero wa pb s rewrite wa | pb = trans (cong₂ _+_ (pattern-count W′ P′ s 0)
                 (trans (count-cong (λ v → zero-half v) vs) (never vs))) refl
    where
    zero-half : ∀ v → ((suc (weight v) ≡ᵇ weight P′ + 0) ∧ agree W′ P′ v) ≡ false
    zero-half v with agree W′ P′ v in a
    ... | false = BP.∧-zeroʳ _
    ... | true = trans (cong (_∧ true) (≡ᵇ-false (weight v) (weight P′ + 0)
                   (NP.≤-trans (NP.≤-reflexive (NP.+-identityʳ (weight P′))) (agree-weight W′ P′ v s a)))) refl
  cases false false (suc k′) wa pb s rewrite wa | pb = trans (cong₂ _+_ (pattern-count W′ P′ s (suc k′))
                   (trans (count-cong (λ v → cong (λ z → (suc (weight v) ≡ᵇ z) ∧ agree W′ P′ v) (NP.+-suc (weight P′) k′)) vs)
                     (pattern-count W′ P′ s k′)))
                 (NP.+-comm (choose (outside W′) (suc k′)) (choose (outside W′) k′))
