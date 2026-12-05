{-# OPTIONS --safe --without-K #-}
-- The law of the two-support rejection sampler (`Probability.RejectionSampling`,
-- one support of weight n, then one of weight m).
--
-- `average`: for every g, summing g(output) over all draw sequences that
-- succeed gives outcomes·Σ_{|U| = n, |V| = m} g(U, V). Dividing by the number
-- of successful sequences: conditional on success, (U, V) is uniform on
-- pairs of supports of weights n and m, so U and V are independent and each
-- uniform on its slice. This is the law that analyses with "independent
-- uniform fixed-weight keys" assume.
module Probability.RejectionLaw where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≡ᵇ_; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base as Maybe
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum)
open import Probability.FixedWeight using (Vector; weight; weight-cong; cons; tail)
open import Probability.WordSums using (Extensional; ext-cons) renaming (sum to Σw; sum-cong to Σw-cong; sum-+ to Σw-+)
open import Probability.RejectionSampling

------------------------------------------------------------------------
-- Sums over words.

Σw-zero : ∀ {n} → Σw {n} (λ _ → 0) ≡ 0
Σw-zero {zero} = refl
Σw-zero {suc n} = cong₂ _+_ (Σw-zero {n}) (Σw-zero {n})

Σw-scale : ∀ {n} c (f : Vector n → ℕ) → Σw (λ v → c * f v) ≡ c * Σw f
Σw-scale {zero} c f = refl
Σw-scale {suc n} c f = trans (cong₂ _+_ (Σw-scale c (λ v → f (cons false v))) (Σw-scale c (λ v → f (cons true v))))
                             (sym (NP.*-distribˡ-+ c _ _))

-- Σ_U [U = W]·h(U) = h(W).
delta : ∀ {n} (W : Vector n) (h : Vector n → ℕ) → Extensional h → Σw (λ U → ind (eqW W U) * h U) ≡ h W
delta {zero} W h ext = trans (NP.+-identityʳ _) (ext (λ ()))
delta {suc n} W h ext with W zero in w0
... | true = trans (cong₂ _+_ (Σw-zero {n}) (delta (tail W) (λ v → h (cons true v)) (ext-cons ext true)))
                   (ext λ { zero → sym w0 ; (suc i) → refl })
... | false = trans (cong (_+ Σw (λ v → ind (false ∧ eqW (tail W) v) * h (cons true v)))
                          (delta (tail W) (λ v → h (cons false v)) (ext-cons ext false)))
                    (trans (cong (h (cons false (tail W)) +_) (Σw-zero {n}))
                           (trans (NP.+-identityʳ _) (ext λ { zero → sym w0 ; (suc i) → refl })))

-- Finite sums commute with sums over words.
swap-Fin : ∀ {N n} (a : Fin N → Vector n → ℕ) → sum (λ d → Σw (a d)) ≡ Σw (λ v → sum (λ d → a d v))
swap-Fin {zero} {n} a = sym (Σw-zero {n})
swap-Fin {suc N} a = trans (cong (Σw (a zero) +_) (swap-Fin (λ d → a (suc d)))) (sym (Σw-+ (a zero) _))

eqW-sound : ∀ {M} (u v : Vector M) → eqW u v ≡ true → ∀ z → u z ≡ v z
eqW-sound {suc M} u v e zero with u zero | v zero
eqW-sound {suc M} u v e zero | true | true = refl
eqW-sound {suc M} u v e zero | false | false = refl
eqW-sound {suc M} u v e zero | true | false with () ← e
eqW-sound {suc M} u v e zero | false | true with () ← e
eqW-sound {suc M} u v e (suc z) = eqW-sound (tail u) (tail v) (∧-right e) z
  where
  ∧-right : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-right {true} e = e

------------------------------------------------------------------------
-- The sampler.

module Law {N M : ℕ} (acc : Fin N → Bool) (res : Fin N → Fin M) {k : ℕ} (fibred : Sampler.Fibred acc res k) where
  open Sampler acc res hiding (outcomes; exhausted; good; bad)
  open Counts N M k using (outcomes)

  ΣV-swap : ∀ F {n} (a : Vec (Fin N) F → Vector n → ℕ) → ΣV F (λ ws → Σw {n} (a ws)) ≡ Σw {n} (λ v → ΣV F (λ ws → a ws v))
  ΣV-swap zero a = refl
  ΣV-swap (suc F) a = trans (sum-cong (λ d → ΣV-swap F (λ ws → a (d ∷ ws)))) (swap-Fin (λ d v → ΣV F (λ ws → a (d ∷ ws) v)))

  ΣV-scale : ∀ F (f : Vec (Fin N) F → ℕ) c → ΣV F (λ ws → f ws * c) ≡ ΣV F f * c
  ΣV-scale zero f c = refl
  ΣV-scale (suc F) f c = trans (sum-cong (λ d → ΣV-scale F (λ ws → f (d ∷ ws)) c)) (sum-scale (λ d → ΣV F (λ ws → f (d ∷ ws))) c)

  -- Shape of the output: weights of the supports.
  Shaped : ℕ → List ℕ → Maybe (List (Vector M)) → Set
  Shaped w ms nothing = ⊤
  Shaped w ms (just []) = ⊥
  Shaped w ms (just (W ∷ Ws)) = weight W ≡ w × Later ms Ws

  shaped : ∀ F used n ms ws → Shaped (weight used + n) ms (run F used n ms ws)
  shaped F used zero [] ws = sym (NP.+-identityʳ _) , tt
  shaped F used zero (m ∷ ms) ws = lift (run F empty m ms ws) (shaped F empty m ms ws)
    where
    lift : ∀ r → Shaped (weight (empty {M}) + m) ms r → Shaped (weight used + 0) (m ∷ ms) (Maybe.map (used ∷_) r)
    lift nothing _ = tt
    lift (just []) ()
    lift (just (W ∷ Ws)) (w , l) = sym (NP.+-identityʳ _) , trans w (cong (_+ m) (weight-empty {M})) , l
  shaped zero used (suc n) ms [] = tt
  shaped (suc F) used (suc n) ms (d ∷ ws) with fresh used d in fr
  ... | true = subst (λ w → Shaped w ms (run F (insert (res d) used) n ms ws))
                     (trans (cong (_+ n) (weight-insert (res d) used (stale fr))) (sym (NP.+-suc _ n)))
                     (shaped F (insert (res d) used) n ms ws)
    where
    stale : ∀ {a u} → a ∧ not u ≡ true → u ≡ false
    stale {true} {false} _ = refl
  ... | false = shaped F used (suc n) ms ws

  ok : ℕ → ℕ → Vector M → Vector M → Bool
  ok n m U V = (weight U ≡ᵇ n) ∧ (weight V ≡ᵇ m)

  match-weights : ∀ o U V w m → Shaped w (m ∷ []) o → match o (U ∷ V ∷ []) ≡ true → weight U ≡ w × weight V ≡ m
  match-weights nothing U V w m _ ()
  match-weights (just []) U V w m ()
  match-weights (just (W ∷ [])) U V w m sh e with eqW W U
  match-weights (just (W ∷ [])) U V w m sh () | true
  match-weights (just (W ∷ [])) U V w m sh () | false
  match-weights (just (W ∷ W′ ∷ [])) U V w m (wW , wW′ , tt) e with eqW W U in eU | eqW W′ V in eV
  ... | true | true = trans (sym (weight-cong (eqW-sound W U eU))) wW , trans (sym (weight-cong (eqW-sound W′ V eV))) wW′
  match-weights (just (W ∷ W′ ∷ [])) U V w m (wW , wW′ , tt) () | true | false
  match-weights (just (W ∷ W′ ∷ [])) U V w m (wW , wW′ , tt) () | false | _
  match-weights (just (W ∷ W′ ∷ _ ∷ _)) U V w m (_ , _ , ())

  private
    ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl zero = refl
    ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

    from-≡ᵇ : ∀ a b → (a ≡ᵇ b) ≡ true → a ≡ b
    from-≡ᵇ a b e = NP.≡ᵇ⇒≡ a b (subst Data.Bool.Base.T (sym e) tt)

    ∧-split : ∀ {a b} → a ∧ b ≡ true → a ≡ true × b ≡ true
    ∧-split {true} {true} _ = refl , refl

  -- Targets with the wrong weights are never produced.
  produced-ok : ∀ F n m U V → produced {k = k} fibred F n (m ∷ []) (U ∷ V ∷ []) ≡ ind (ok n m U V) * outcomes F 0 n (m ∷ [])
  produced-ok F n m U V with ok n m U V in okv
  ... | true = trans (uniform {k = k} fibred F n (m ∷ []) U (V ∷ []) (from-≡ᵇ _ _ (proj₁ (∧-split okv))) (from-≡ᵇ _ _ (proj₂ (∧-split okv)) , tt))
                     (sym (NP.+-identityʳ _))
  ... | false = trans (ΣV-cong F (λ ws → cong ind (never ws))) (trans (ΣV-const F 0) (NP.*-zeroʳ (N ^ F)))
    where
    never : ∀ ws → match (run F empty n (m ∷ []) ws) (U ∷ V ∷ []) ≡ false
    never ws with match (run F empty n (m ∷ []) ws) (U ∷ V ∷ []) in e
    ... | false = refl
    ... | true with match-weights (run F empty n (m ∷ []) ws) U V (weight (empty {M}) + n) m (shaped F empty n (m ∷ []) ws) e
    ...   | wU , wV with () ← trans (sym okv) (cong₂ _∧_ (trans (cong (_≡ᵇ n) (trans wU (cong (_+ n) (weight-empty {M})))) (≡ᵇ-refl n))
                                                            (trans (cong (_≡ᵇ m) wV) (≡ᵇ-refl m)))

  -- value g o: g applied to the two supports, 0 on failure.
  value : (Vector M → Vector M → ℕ) → Maybe (List (Vector M)) → ℕ
  value g (just (U ∷ V ∷ [])) = g U V
  value g _ = 0

  Extensional₂ : (Vector M → Vector M → ℕ) → Set
  Extensional₂ g = (∀ V → Extensional (λ U → g U V)) × (∀ U → Extensional (g U))

  -- value g o = Σ_{U,V} [o = (U, V)]·g(U, V).
  value-delta : ∀ g → Extensional₂ g → ∀ o → value g o ≡ Σw {M} (λ U → Σw {M} (λ V → ind (match o (U ∷ V ∷ [])) * g U V))
  value-delta g (eU , eV) nothing = sym (trans (Σw-cong {M} (λ U → Σw-zero {M})) (Σw-zero {M}))
  value-delta g (eU , eV) (just []) = sym (trans (Σw-cong {M} (λ U → Σw-zero {M})) (Σw-zero {M}))
  value-delta g (eU , eV) (just (W ∷ [])) = sym (trans (Σw-cong {M} (λ U → Σw-cong {M} (λ V → cong (λ b → ind b * g U V) (BP.∧-zeroʳ (eqW W U)))))
                                                 (trans (Σw-cong {M} (λ U → Σw-zero {M})) (Σw-zero {M})))
  value-delta g (eU , eV) (just (W ∷ W′ ∷ [])) = sym (begin
    Σw {M} (λ U → Σw {M} (λ V → ind (eqW W U ∧ (eqW W′ V ∧ true)) * g U V))
      ≡⟨ Σw-cong {M} (λ U → Σw-cong {M} (λ V → split (eqW W U) (eqW W′ V) (g U V))) ⟩
    Σw {M} (λ U → Σw {M} (λ V → ind (eqW W U) * (ind (eqW W′ V) * g U V)))
      ≡⟨ Σw-cong {M} (λ U → Σw-scale (ind (eqW W U)) (λ V → ind (eqW W′ V) * g U V)) ⟩
    Σw {M} (λ U → ind (eqW W U) * Σw {M} (λ V → ind (eqW W′ V) * g U V))
      ≡⟨ Σw-cong {M} (λ U → cong (ind (eqW W U) *_) (delta W′ (g U) (eV U))) ⟩
    Σw {M} (λ U → ind (eqW W U) * g U W′)
      ≡⟨ delta W (λ U → g U W′) (eU W′) ⟩
    g W W′ ∎)
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    split : ∀ a b x → ind (a ∧ (b ∧ true)) * x ≡ ind a * (ind b * x)
    split false b x = refl
    split true false x = refl
    split true true x = cong (_+ 0) (sym (NP.+-identityʳ x))
  value-delta g (eU , eV) (just (W ∷ W′ ∷ W″ ∷ Ws)) = sym (trans (Σw-cong {M} (λ U → Σw-cong {M} (λ V →
      cong (λ b → ind b * g U V) (trans (cong (eqW W U ∧_) (BP.∧-zeroʳ (eqW W′ V))) (BP.∧-zeroʳ (eqW W U))))))
      (trans (Σw-cong {M} (λ U → Σw-zero {M})) (Σw-zero {M})))

  -- The law of the output.
  average : ∀ F n m g → Extensional₂ g →
    ΣV F (λ ws → value g (run F empty n (m ∷ []) ws)) ≡ outcomes F 0 n (m ∷ []) * Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V) * g U V))
  average F n m g ext = begin
    ΣV F (λ ws → value g (run F empty n (m ∷ []) ws))
      ≡⟨ ΣV-cong F (λ ws → value-delta g ext (run F empty n (m ∷ []) ws)) ⟩
    ΣV F (λ ws → Σw {M} (λ U → Σw {M} (λ V → ind (match (run F empty n (m ∷ []) ws) (U ∷ V ∷ [])) * g U V)))
      ≡⟨ ΣV-swap F {M} _ ⟩
    Σw {M} (λ U → ΣV F (λ ws → Σw {M} (λ V → ind (match (run F empty n (m ∷ []) ws) (U ∷ V ∷ [])) * g U V)))
      ≡⟨ Σw-cong {M} (λ U → ΣV-swap F {M} _) ⟩
    Σw {M} (λ U → Σw {M} (λ V → ΣV F (λ ws → ind (match (run F empty n (m ∷ []) ws) (U ∷ V ∷ [])) * g U V)))
      ≡⟨ Σw-cong {M} (λ U → Σw-cong {M} (λ V → ΣV-scale F _ (g U V))) ⟩
    Σw {M} (λ U → Σw {M} (λ V → produced {k = k} fibred F n (m ∷ []) (U ∷ V ∷ []) * g U V))
      ≡⟨ Σw-cong {M} (λ U → Σw-cong {M} (λ V → cong (_* g U V) (produced-ok F n m U V))) ⟩
    Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V) * O * g U V))
      ≡⟨ Σw-cong {M} (λ U → Σw-cong {M} (λ V → re (ind (ok n m U V)) O (g U V))) ⟩
    Σw {M} (λ U → Σw {M} (λ V → O * (ind (ok n m U V) * g U V)))
      ≡⟨ Σw-cong {M} (λ U → Σw-scale {M} O _) ⟩
    Σw {M} (λ U → O * Σw {M} (λ V → ind (ok n m U V) * g U V))
      ≡⟨ Σw-scale {M} O _ ⟩
    O * Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V) * g U V)) ∎
    where
    open Relation.Binary.PropositionalEquality.≡-Reasoning
    import Relation.Binary.PropositionalEquality
    O = outcomes F 0 n (m ∷ [])
    re : ∀ a o x → a * o * x ≡ o * (a * x)
    re a o x = trans (cong (_* x) (NP.*-comm a o)) (NP.*-assoc o a x)

  -- At most N^F draw sequences succeed, and each success produces one pair
  -- of the slice: outcomes·#slice ≤ N^F.
  value-one : ∀ o → value (λ _ _ → 1) o ≤ 1
  value-one (just (U ∷ V ∷ [])) = NP.≤-refl
  value-one nothing = z≤n
  value-one (just []) = z≤n
  value-one (just (_ ∷ [])) = z≤n
  value-one (just (_ ∷ _ ∷ _ ∷ _)) = z≤n

  pairs : ℕ → ℕ → ℕ
  pairs n m = Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V)))

  successes : ∀ F n m → outcomes F 0 n (m ∷ []) * pairs n m ≤ N ^ F
  successes F n m = begin
    outcomes F 0 n (m ∷ []) * pairs n m
      ≡⟨ cong (outcomes F 0 n (m ∷ []) *_) (Σw-cong {M} (λ U → Σw-cong {M} (λ V → sym (NP.*-identityʳ _)))) ⟩
    outcomes F 0 n (m ∷ []) * Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V) * 1))
      ≡⟨ average F n m (λ _ _ → 1) ((λ _ _ → refl) , (λ _ _ → refl)) ⟨
    ΣV F (λ ws → value (λ _ _ → 1) (run F empty n (m ∷ []) ws))
      ≤⟨ ΣV-mono F (λ ws → value-one (run F empty n (m ∷ []) ws)) ⟩
    ΣV F (λ _ → 1)
      ≡⟨ ΣV-const F 1 ⟩
    N ^ F * 1
      ≡⟨ NP.*-identityʳ _ ⟩
    N ^ F ∎
    where open NP.≤-Reasoning

  -- Transfer to the uniform law: for g ≥ 0, the expectation of g over the
  -- sampler (0 on exhaustion) is at most its expectation over uniform pairs:
  --   #slice · Σ_ws value g ≤ N^F · Σ_{|U| = n, |V| = m} g(U, V).
  transfer : ∀ F n m g → Extensional₂ g →
    pairs n m * ΣV F (λ ws → value g (run F empty n (m ∷ []) ws))
      ≤ N ^ F * Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V) * g U V))
  transfer F n m g ext = begin
    pairs n m * ΣV F (λ ws → value g (run F empty n (m ∷ []) ws))
      ≡⟨ cong (pairs n m *_) (average F n m g ext) ⟩
    pairs n m * (O * G)
      ≡⟨ sym (NP.*-assoc (pairs n m) O G) ⟩
    pairs n m * O * G
      ≡⟨ cong (_* G) (NP.*-comm (pairs n m) O) ⟩
    O * pairs n m * G
      ≤⟨ NP.*-monoˡ-≤ G (successes F n m) ⟩
    N ^ F * G ∎
    where open NP.≤-Reasoning
          O = outcomes F 0 n (m ∷ [])
          G = Σw {M} (λ U → Σw {M} (λ V → ind (ok n m U V) * g U V))
