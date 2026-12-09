{-# OPTIONS --safe --without-K #-}
-- Finite setoids and natural-number sums over them.
--
-- A finite setoid lists its elements so that every x is equivalent to
-- exactly one listed element (`once`), and decides its equivalence. Sums
-- Σ_x g(x) are list totals; they are meaningful for functions g that
-- respect the equivalence (`Respects`).
--
-- For a map f : A → B between finite setoids, the fibre size
--   N_f(b) = #{a : f a ≈ b}
-- gives the change of variables (`Map.sum-fibres`)
--   Σ_a g(f a) = Σ_b N_f(b)·g(b),
-- the basic identity of double counting. Consequences:
--   * `Map.uniform`: if every fibre has c elements, Σ_a g(f a) = c·Σ_b g(b);
--   * `Map.Injective.fibre-at`: an injective map has fibre size 1 over
--     every point it hits;
--   * `Map.Injective.bijective`: an injective map between finite setoids
--     of the same size hits every point exactly once (pigeonhole), so it
--     preserves sums.
--
-- Instances: `fin n` and vectors of a finite setoid (`vectors`), with
-- Σ_{x ∷ v} g = Σ_x Σ_v g(x ∷ v) (`sum-cons`) and Σ_v Π_j g_j(v_j) =
-- Π_j Σ_x g_j(x) (`sum-product`). `transport` moves a
-- finite setoid along a map with a section (for example Fin p → ℤ/p);
-- `reequate` moves it to an equivalent relation on the same carrier, and
-- `redecide` replaces its decision procedure. `bool` lists the Booleans.
module Probability.Finite where

open import Level using (Level; 0ℓ)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as F
import Data.Fin.Properties as FP
open import Data.List.Base using (List; []; _∷_; _++_; map; concatMap; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?; satisfied)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Decidable using (Dec; yes; no; does; map′)
open import Relation.Nullary.Negation using (¬_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (count; count-cong; count-map; count-++; count-total; count-none; total; total-cong; total-+)
open import Probability.ListTotals using (total-++; total-map; total-gated; total-gated-constant; total-scale)
open import Probability.Counting using (E)
import Data.List.Base

------------------------------------------------------------------------
-- List totals.

total-zero : ∀ {A : Set} (xs : List A) → total (λ _ → 0) xs ≡ 0
total-zero xs = total-scale 0 (λ _ → 0) xs

-- Σ_x Σ_y h x y = Σ_y Σ_x h x y.
total-swap : ∀ {A B : Set} (h : A → B → ℕ) xs ys →
  total (λ x → total (h x) ys) xs ≡ total (λ y → total (λ x → h x y) xs) ys
total-swap h [] ys = sym (total-zero ys)
total-swap h (x ∷ xs) ys = trans (cong (total (h x) ys +_) (total-swap h xs ys))
  (sym (total-+ (h x) (λ y → total (λ x′ → h x′ y) xs) ys))

total-concatMap : ∀ {A B : Set} (g : B → ℕ) (f : A → List B) xs →
  total g (concatMap f xs) ≡ total (λ x → total g (f x)) xs
total-concatMap g f [] = refl
total-concatMap g f (x ∷ xs) = trans (total-++ g (f x) (concatMap f xs)) (cong (total g (f x) +_) (total-concatMap g f xs))

total-scaleʳ : ∀ {A : Set} c (g : A → ℕ) xs → total (λ x → g x * c) xs ≡ total g xs * c
total-scaleʳ c g xs = trans (total-cong (λ x → NP.*-comm (g x) c) xs) (trans (total-scale c g xs) (NP.*-comm c (total g xs)))

total-mono : ∀ {A : Set} {u v : A → ℕ} → (∀ x → u x ≤ v x) → ∀ xs → total u xs ≤ total v xs
total-mono le [] = z≤n
total-mono le (x ∷ xs) = NP.+-mono-≤ (le x) (total-mono le xs)

-- Pointwise below with the same total: equal on every listed element.
squeeze : ∀ {A : Set} {u v : A → ℕ} → (∀ x → u x ≤ v x) → ∀ xs → total u xs ≡ total v xs → All (λ x → u x ≡ v x) xs
squeeze le [] e = []
squeeze {u = u} {v} le (x ∷ xs) e = head ∷ squeeze le xs (NP.+-cancelˡ-≡ (u x) _ _ (trans e (cong (_+ total v xs) (sym head))))
  where
  head : u x ≡ v x
  head = NP.≤-antisym (le x) (NP.+-cancelʳ-≤ (total v xs) (v x) (u x)
    (P.subst (_≤ u x + total v xs) e (NP.+-monoʳ-≤ (u x) (total-mono le xs))))

-- Total of the constant 1 is the length.
total-one : ∀ {A : Set} (xs : List A) → total (λ _ → 1) xs ≡ length xs
total-one [] = refl
total-one (x ∷ xs) = cong suc (total-one xs)

------------------------------------------------------------------------
-- Decisions of equivalent propositions agree.

same-does : ∀ {a b} {X : Set a} {Y : Set b} → (X → Y) → (Y → X) → (x : Dec X) (y : Dec Y) → does x ≡ does y
same-does to from (yes x) (yes y) = refl
same-does to from (yes x) (no ¬y) = ⊥-elim (¬y (to x))
same-does to from (no ¬x) (yes y) = ⊥-elim (¬x (from y))
same-does to from (no _) (no _) = refl

does-true : ∀ {a} {X : Set a} (x : Dec X) → does x ≡ true → X
does-true (yes x) _ = x
does-true (no _) ()

-- No listed element satisfies the decided predicate.
count-absent : ∀ {a} {A : Set} {X : A → Set a} (d : ∀ x → Dec (X x)) xs → ¬ Any X xs → count (λ x → does (d x)) xs ≡ 0
count-absent d [] _ = refl
count-absent d (x ∷ xs) ¬any with d x
... | yes p = ⊥-elim (¬any (here p))
... | no _ = count-absent d xs (¬any ∘ there)

count-present : ∀ {a} {A : Set} {X : A → Set a} (d : ∀ x → Dec (X x)) xs {n} → count (λ x → does (d x)) xs ≡ suc n → Any X xs
count-present d (x ∷ xs) e with d x
... | yes p = here p
... | no _ = there (count-present d xs e)

lookup-all : ∀ {a b} {A : Set} {X : A → Set a} {Y : A → Set b} {xs} → All X xs → Any Y xs → Σ A (λ x → X x × Y x)
lookup-all (px ∷ _) (here py) = _ , px , py
lookup-all (_ ∷ pxs) (there i) = lookup-all pxs i

------------------------------------------------------------------------
-- Finite setoids.

record Finite {ℓ} (S : Setoid 0ℓ ℓ) : Set ℓ where
  open Setoid S using (Carrier; _≈_) renaming (sym to ≈-sym; trans to ≈-trans)
  field
    elements : List Carrier
    _≟_ : Decidable _≈_
    once : ∀ x → count (λ y → does (x ≟ y)) elements ≡ 1

  size : ℕ
  size = length elements

  Respects : (Carrier → ℕ) → Set ℓ
  Respects g = ∀ {x y} → x ≈ y → g x ≡ g y

  sum : (Carrier → ℕ) → ℕ
  sum g = total g elements

  sum-cong : ∀ {g h} → (∀ x → g x ≡ h x) → sum g ≡ sum h
  sum-cong e = total-cong e elements

  sum-one : sum (λ _ → 1) ≡ size
  sum-one = total-one elements

  does-congʳ : ∀ x {y z} → y ≈ z → does (x ≟ y) ≡ does (x ≟ z)
  does-congʳ x {y} {z} y≈z = same-does (λ x≈y → ≈-trans x≈y y≈z) (λ x≈z → ≈-trans x≈z (≈-sym y≈z)) (x ≟ y) (x ≟ z)

  does-sym : ∀ x y → does (x ≟ y) ≡ does (y ≟ x)
  does-sym x y = same-does ≈-sym ≈-sym (x ≟ y) (y ≟ x)

  -- Σ_y [x ≈ y]·g(y) = g(x).
  pick : ∀ g → Respects g → ∀ x → sum (λ y → if does (x ≟ y) then g y else 0) ≡ g x
  pick g resp x = trans (total-gated (λ y → does (x ≟ y)) g (g x) gate elements)
    (trans (cong (_* g x) (once x)) (NP.+-identityʳ (g x)))
    where
    gate : ∀ y → does (x ≟ y) ≡ true → g y ≡ g x
    gate y e = sym (resp (does-true (x ≟ y) e))

  -- Every element is equivalent to a listed one.
  listed : ∀ x → Any (x ≈_) elements
  listed x = count-present (x ≟_) elements (once x)

open Finite public using (elements; once; size; Respects; sum; sum-cong; sum-one; pick)

------------------------------------------------------------------------
-- Maps between finite setoids.

module Map {ℓ ℓ′} {S : Setoid 0ℓ ℓ} {T : Setoid 0ℓ ℓ′} (FS : Finite S) (FT : Finite T)
           (f : Setoid.Carrier S → Setoid.Carrier T) where
  private
    module S = Setoid S
    module T = Setoid T
    module FS = Finite FS
    module FT = Finite FT

  -- N_f(b) = #{a : f a ≈ b}.
  fibre : T.Carrier → ℕ
  fibre b = count (λ a → does (f a FT.≟ b)) FS.elements

  fibre-respects : FT.Respects fibre
  fibre-respects b≈b′ = count-cong (λ a → FT.does-congʳ (f a) b≈b′) FS.elements

  -- Change of variables: Σ_a g(f a) = Σ_b N_f(b)·g(b).
  sum-fibres : ∀ g → FT.Respects g → FS.sum (λ a → g (f a)) ≡ FT.sum (λ b → fibre b * g b)
  sum-fibres g resp = begin
    FS.sum (λ a → g (f a))
      ≡⟨ FS.sum-cong (λ a → sym (FT.pick g resp (f a))) ⟩
    FS.sum (λ a → FT.sum (λ b → if does (f a FT.≟ b) then g b else 0))
      ≡⟨ total-swap (λ a b → if does (f a FT.≟ b) then g b else 0) FS.elements FT.elements ⟩
    FT.sum (λ b → FS.sum (λ a → if does (f a FT.≟ b) then g b else 0))
      ≡⟨ FT.sum-cong (λ b → total-gated-constant (λ a → does (f a FT.≟ b)) (g b) FS.elements) ⟩
    FT.sum (λ b → fibre b * g b) ∎
    where open P.≡-Reasoning

  -- Σ_b N_f(b) = |A|.
  fibres-total : FT.sum fibre ≡ FS.size
  fibres-total = trans (FT.sum-cong (λ b → sym (NP.*-identityʳ (fibre b))))
    (trans (sym (sum-fibres (λ _ → 1) (λ _ → refl))) FS.sum-one)

  -- Count only inputs satisfying q, allowing many inputs to share an image.
  restricted-image-bound : (q : S.Carrier → Bool) (p : T.Carrier → Bool) →
    (∀ {x y} → x S.≈ y → f x T.≈ f y) →
    (∀ {x y} → x S.≈ y → q x ≡ q y) →
    (∀ b → p b ≡ true → Σ S.Carrier (λ a → q a ≡ true × f a T.≈ b)) →
    count p FT.elements ≤ count q FS.elements
  restricted-image-bound q p f-cong q-cong covered = NP.≤-trans
    (P.subst (_≤ total restricted FT.elements) (sym (count-total p FT.elements)) (total-mono point FT.elements))
    (NP.≤-reflexive (trans (total-cong (λ b → count-total (predicate b) FS.elements) FT.elements)
      (trans (total-swap (λ b a → if predicate b a then 1 else 0) FT.elements FS.elements)
        (trans (total-cong inner FS.elements) (sym (count-total q FS.elements))))))
    where
    predicate : T.Carrier → S.Carrier → Bool
    predicate b a = q a ∧ does (f a FT.≟ b)
    restricted : T.Carrier → ℕ
    restricted b = count (predicate b) FS.elements
    hit : ∀ {A : Set} (pred : A → Bool) xs → Any (λ x → pred x ≡ true) xs → 1 ≤ count pred xs
    hit pred (x ∷ xs) (here px) rewrite px = s≤s z≤n
    hit pred (x ∷ xs) (there pxs) with pred x
    ... | true = s≤s z≤n
    ... | false = hit pred xs pxs
    present : ∀ a b → q a ≡ true → f a T.≈ b → Any (λ x → predicate b x ≡ true) FS.elements
    present a b qa fab = Data.List.Relation.Unary.Any.map witness (FS.listed a)
      where
      import Data.List.Relation.Unary.Any
      witness : ∀ {x} → a S.≈ x → predicate b x ≡ true
      witness {x} aa′ with f x FT.≟ b
      ... | yes _ = trans (cong (λ z → z ∧ true) (trans (sym (q-cong aa′)) qa)) refl
      ... | no notfx = ⊥-elim (notfx (T.trans (T.sym (f-cong aa′)) fab))
    point : ∀ b → (if p b then 1 else 0) ≤ restricted b
    point b with p b in eq
    ... | false = z≤n
    ... | true with covered b eq
    ...   | a , qa , fab = hit (predicate b) FS.elements (present a b qa fab)
    inner : ∀ a → total (λ b → if predicate b a then 1 else 0) FT.elements ≡ (if q a then 1 else 0)
    inner a with q a
    ... | false = total-zero FT.elements
    ... | true = trans (sym (count-total (λ b → does (f a FT.≟ b)) FT.elements)) (FT.once (f a))

  -- Fibres of constant size c.
  uniform : ∀ c → (∀ b → fibre b ≡ c) → ∀ g → FT.Respects g → FS.sum (λ a → g (f a)) ≡ c * FT.sum g
  uniform c same g resp = trans (sum-fibres g resp)
    (trans (FT.sum-cong (λ b → cong (_* g b) (same b))) (total-scale c g FT.elements))

  module Injective (f-cong : ∀ {a a′} → a S.≈ a′ → f a T.≈ f a′)
                   (injective : ∀ {a a′} → f a T.≈ f a′ → a S.≈ a′) where

    -- Over a point it hits, an injective map has exactly one preimage.
    fibre-at : ∀ a₀ b → f a₀ T.≈ b → fibre b ≡ 1
    fibre-at a₀ b e = trans (count-cong (λ a → same-does
        (λ fa≈b → injective (T.trans e (T.sym fa≈b)))
        (λ a₀≈a → T.trans (T.sym (f-cong a₀≈a)) e) (f a FT.≟ b) (a₀ FS.≟ a)) FS.elements)
      (FS.once a₀)

    fibre-≤ : ∀ b → fibre b ≤ 1
    fibre-≤ b with any? (λ a → f a FT.≟ b) FS.elements
    ... | yes hit = NP.≤-reflexive (fibre-at _ b (proj₂ (satisfied hit)))
    ... | no miss = P.subst (_≤ 1) (sym (count-absent (λ a → f a FT.≟ b) FS.elements miss)) z≤n

    -- Pigeonhole: injective between finite setoids of equal size is
    -- bijective.
    bijective : FS.size ≡ FT.size → ∀ b → fibre b ≡ 1
    bijective same b = go (lookup-all ones (FT.listed b))
      where
      ones : All (λ b′ → fibre b′ ≡ 1) FT.elements
      ones = squeeze fibre-≤ FT.elements (trans fibres-total (trans same (sym FT.sum-one)))
      go : Σ T.Carrier (λ b′ → fibre b′ ≡ 1 × b T.≈ b′) → fibre b ≡ 1
      go (b′ , one , b≈b′) = trans (fibre-respects b≈b′) one

    preserves : FS.size ≡ FT.size → ∀ g → FT.Respects g → FS.sum (λ a → g (f a)) ≡ FT.sum g
    preserves same g resp = trans (uniform 1 (bijective same) g resp) (NP.*-identityˡ (FT.sum g))

    -- An injection preserves at most the total nonnegative weight.
    weighted-bound : ∀ g → FT.Respects g → FS.sum (λ a → g (f a)) ≤ FT.sum g
    weighted-bound g resp = NP.≤-trans (NP.≤-reflexive (sum-fibres g resp))
      (total-mono (λ b → NP.≤-trans (NP.*-mono-≤ (fibre-≤ b) NP.≤-refl)
        (NP.≤-reflexive (NP.*-identityˡ (g b)))) FT.elements)

------------------------------------------------------------------------
-- Instances.

private
  fins : ∀ n → List (Fin n)
  fins zero = []
  fins (suc n) = F.zero ∷ map F.suc (fins n)

  fins-none : ∀ n → count (λ y → does (F.zero FP.≟ y)) (map F.suc (fins n)) ≡ 0
  fins-none n = trans (count-map _ F.suc (fins n)) (count-none _ (λ _ → refl) (fins n))

  fins-once : ∀ n (x : Fin n) → count (λ y → does (x FP.≟ y)) (fins n) ≡ 1
  fins-once (suc n) F.zero = cong suc (fins-none n)
  fins-once (suc n) (F.suc x) = trans (count-map _ F.suc (fins n)) (fins-once n x)

fin : ∀ n → Finite (P.setoid (Fin n))
fin n = record { elements = fins n ; _≟_ = FP._≟_ ; once = fins-once n }

-- The image of a finite setoid under a map with a section: f (g y) ≈ y,
-- and f x ≈ y exactly when x ≈ g y.
transport : ∀ {ℓ ℓ′} {S : Setoid 0ℓ ℓ} {T : Setoid 0ℓ ℓ′} → Finite S → (Td : Decidable (Setoid._≈_ T))
  (f : Setoid.Carrier S → Setoid.Carrier T) (g : Setoid.Carrier T → Setoid.Carrier S) →
  (∀ {x y} → Setoid._≈_ T y (f x) → Setoid._≈_ S (g y) x) → (∀ {x y} → Setoid._≈_ S (g y) x → Setoid._≈_ T y (f x)) →
  Finite T
transport FS Td f g to from = record
  { elements = map f (Finite.elements FS)
  ; _≟_ = Td
  ; once = λ y → trans (count-map _ f (Finite.elements FS))
      (trans (count-cong (λ x → same-does to from (Td y (f x)) (Finite._≟_ FS (g y) x)) (Finite.elements FS)) (Finite.once FS (g y))) }

-- The same elements with another decision procedure.
redecide : ∀ {ℓ} {S : Setoid 0ℓ ℓ} → Finite S → Decidable (Setoid._≈_ S) → Finite S
redecide FS d = record
  { elements = Finite.elements FS
  ; _≟_ = d
  ; once = λ x → trans (count-cong (λ y → same-does (λ e → e) (λ e → e) (d x y) (Finite._≟_ FS x y)) (Finite.elements FS))
      (Finite.once FS x) }

-- Booleans.
bool : Finite (P.setoid Bool)
bool = record { elements = false ∷ true ∷ [] ; _≟_ = Data.Bool.Properties._≟_ ; once = λ { false → refl ; true → refl } }
  where import Data.Bool.Properties

-- The same elements are finite for an equivalent relation.
reequate : ∀ {ℓ ℓ′} {S : Setoid 0ℓ ℓ} (FS : Finite S) {_≈′_ : Rel (Setoid.Carrier S) ℓ′} (eqv : IsEquivalence _≈′_) →
  (∀ {x y} → Setoid._≈_ S x y → x ≈′ y) → (∀ {x y} → x ≈′ y → Setoid._≈_ S x y) → Finite (record { isEquivalence = eqv })
reequate FS eqv to from = record
  { elements = Finite.elements FS
  ; _≟_ = λ x y → map′ to from (Finite._≟_ FS x y)
  ; once = Finite.once FS }

module _ {ℓ} {S : Setoid 0ℓ ℓ} (FS : Finite S) where
  private
    module S = Setoid S
    module FS = Finite FS

  private
    vecs : ∀ k → List (Vec S.Carrier k)
    vecs zero = [] ∷ []
    vecs (suc k) = concatMap (λ x → map (x ∷_) (vecs k)) FS.elements

    vecs-once : ∀ k (v : Vec S.Carrier k) → count (λ w → does (PW.decidable FS._≟_ v w)) (vecs k) ≡ 1
    vecs-once zero [] = refl
    vecs-once (suc k) (x ∷ v) = begin
      count (λ w → does (PW.decidable FS._≟_ (x ∷ v) w)) (concatMap (λ y → map (y ∷_) (vecs k)) FS.elements)
        ≡⟨ count-total (λ w → does (PW.decidable FS._≟_ (x ∷ v) w)) (concatMap (λ y → map (y ∷_) (vecs k)) FS.elements) ⟩
      total (λ w → if does (PW.decidable FS._≟_ (x ∷ v) w) then 1 else 0) (concatMap (λ y → map (y ∷_) (vecs k)) FS.elements)
        ≡⟨ total-concatMap _ (λ y → map (y ∷_) (vecs k)) FS.elements ⟩
      FS.sum (λ y → total (λ w → if does (PW.decidable FS._≟_ (x ∷ v) w) then 1 else 0) (map (y ∷_) (vecs k)))
        ≡⟨ FS.sum-cong (λ y → trans (total-map _ (y ∷_) (vecs k)) (split y)) ⟩
      FS.sum (λ y → if does (x FS.≟ y) then 1 else 0)
        ≡⟨ trans (sym (count-total _ FS.elements)) (FS.once x) ⟩
      1 ∎
      where
      open P.≡-Reasoning
      split : ∀ y → total (λ w → if does (x FS.≟ y) ∧ does (PW.decidable FS._≟_ v w) then 1 else 0) (vecs k)
                ≡ (if does (x FS.≟ y) then 1 else 0)
      split y with does (x FS.≟ y)
      ... | true = trans (sym (count-total _ (vecs k))) (vecs-once k v)
      ... | false = total-zero (vecs k)

  -- Vectors of length k, compared pointwise.
  vectors : ∀ k → Finite (PW.setoid S k)
  vectors k = record { elements = vecs k ; _≟_ = PW.decidable FS._≟_ ; once = vecs-once k }

  -- Σ_{x ∷ v} g = Σ_x Σ_v g(x ∷ v).
  sum-cons : ∀ k (g : Vec S.Carrier (suc k) → ℕ) → sum (vectors (suc k)) g ≡ FS.sum (λ x → sum (vectors k) (λ v → g (x ∷ v)))
  sum-cons k g = trans (total-concatMap g _ FS.elements) (FS.sum-cong (λ x → total-map g (x ∷_) (elements (vectors k))))

  vectors-size : ∀ k → size (vectors k) ≡ FS.size ^ k
  vectors-size zero = refl
  vectors-size (suc k) = begin
    size (vectors (suc k))       ≡⟨ sym (sum-one (vectors (suc k))) ⟩
    sum (vectors (suc k)) (λ _ → 1) ≡⟨ sum-cons k (λ _ → 1) ⟩
    FS.sum (λ _ → sum (vectors k) (λ _ → 1)) ≡⟨ FS.sum-cong (λ _ → trans (sum-one (vectors k)) (vectors-size k)) ⟩
    FS.sum (λ _ → FS.size ^ k)  ≡⟨ trans (FS.sum-cong (λ _ → sym (NP.*-identityʳ (FS.size ^ k)))) (total-scale (FS.size ^ k) (λ _ → 1) FS.elements) ⟩
    FS.size ^ k * FS.sum (λ _ → 1) ≡⟨ trans (cong (FS.size ^ k *_) FS.sum-one) (NP.*-comm (FS.size ^ k) FS.size) ⟩
    FS.size ^ suc k ∎
    where open P.≡-Reasoning

  -- The first a coordinates of a uniform vector of length a + b are
  -- uniform, each prefix occurring q^b times:
  -- Σ_v g(front v) = q^b · Σ_y g(y).
  front : ∀ a {b} → Vec S.Carrier (a + b) → Vec S.Carrier a
  front zero v = []
  front (suc a) (x ∷ v) = x ∷ front a v

  sum-front : ∀ a b (g : Vec S.Carrier a → ℕ) → sum (vectors (a + b)) (λ v → g (front a v)) ≡ FS.size ^ b * sum (vectors a) g
  sum-front zero b g = begin
    sum (vectors b) (λ _ → g [])   ≡⟨ trans (sum-cong (vectors b) (λ _ → sym (NP.*-identityʳ (g [])))) (total-scale (g []) (λ _ → 1) (elements (vectors b))) ⟩
    g [] * sum (vectors b) (λ _ → 1) ≡⟨ cong (g [] *_) (trans (sum-one (vectors b)) (vectors-size b)) ⟩
    g [] * FS.size ^ b              ≡⟨ trans (NP.*-comm (g []) _) (cong (FS.size ^ b *_) (sym (NP.+-identityʳ (g [])))) ⟩
    FS.size ^ b * (g [] + 0) ∎
    where open P.≡-Reasoning
  sum-front (suc a) b g = begin
    sum (vectors (suc a + b)) (λ v → g (front (suc a) v))
      ≡⟨ sum-cons (a + b) _ ⟩
    FS.sum (λ x → sum (vectors (a + b)) (λ v → g (x ∷ front a v)))
      ≡⟨ FS.sum-cong (λ x → sum-front a b (λ y → g (x ∷ y))) ⟩
    FS.sum (λ x → FS.size ^ b * sum (vectors a) (λ y → g (x ∷ y)))
      ≡⟨ total-scale (FS.size ^ b) _ FS.elements ⟩
    FS.size ^ b * FS.sum (λ x → sum (vectors a) (λ y → g (x ∷ y)))
      ≡⟨ cong (FS.size ^ b *_) (sym (sum-cons a g)) ⟩
    FS.size ^ b * sum (vectors (suc a)) g ∎
    where open P.≡-Reasoning

  -- Π_{j<k} g_j(v_j) sums to Π_{j<k} Σ_x g_j(x): coordinates of a uniform
  -- vector are independent.
  product : ∀ {k} → (Fin k → ℕ) → ℕ
  product {zero} h = 1
  product {suc k} h = h F.zero * product (h ∘ F.suc)

  sum-product : ∀ k (g : Fin k → S.Carrier → ℕ) →
    sum (vectors k) (λ v → product (λ j → g j (Data.Vec.Base.lookup v j))) ≡ product (λ j → FS.sum (g j))
  sum-product zero g = refl
  sum-product (suc k) g = begin
    sum (vectors (suc k)) (λ v → product (λ j → g j (Data.Vec.Base.lookup v j)))
      ≡⟨ sum-cons k _ ⟩
    FS.sum (λ x → sum (vectors k) (λ v → g F.zero x * product (λ j → g (F.suc j) (Data.Vec.Base.lookup v j))))
      ≡⟨ FS.sum-cong (λ x → total-scale (g F.zero x) _ (elements (vectors k))) ⟩
    FS.sum (λ x → g F.zero x * sum (vectors k) (λ v → product (λ j → g (F.suc j) (Data.Vec.Base.lookup v j))))
      ≡⟨ FS.sum-cong (λ x → cong (g F.zero x *_) (sum-product k (g ∘ F.suc))) ⟩
    FS.sum (λ x → g F.zero x * product (λ j → FS.sum (g (F.suc j))))
      ≡⟨ total-scaleʳ (product (λ j → FS.sum (g (F.suc j)))) (g F.zero) FS.elements ⟩
    FS.sum (g F.zero) * product (λ j → FS.sum (g (F.suc j))) ∎
    where open P.≡-Reasoning

-- Vectors under propositional equality.
vectors≡ : ∀ {A : Set} → Finite (P.setoid A) → ∀ k → Finite (P.setoid (Vec A k))
vectors≡ FA k = reequate (vectors FA k) P.isEquivalence PW.Pointwise-≡⇒≡ PW.≡⇒Pointwise-≡

------------------------------------------------------------------------
-- Weighted sums over outcomes indexed by Fin (`Probability.Counting.E`).

-- Outcomes listed by xs, indexed by their positions.
E-list : ∀ {A : Set} (W G : A → ℕ) (xs : List A) →
  E (λ ω → W (Data.List.Base.lookup xs ω)) (λ ω → G (Data.List.Base.lookup xs ω)) ≡ total (λ x → W x * G x) xs
E-list W G [] = refl
E-list W G (x ∷ xs) = cong (W x * G x +_) (E-list W G xs)

E-fin : ∀ {z} (w g : Fin z → ℕ) → total (λ i → w i * g i) (elements (fin z)) ≡ E w g
E-fin {zero} w g = refl
E-fin {suc z} w g = cong (w F.zero * g F.zero +_) (trans (total-map _ F.suc (fins z)) (E-fin (w ∘ F.suc) (g ∘ F.suc)))
