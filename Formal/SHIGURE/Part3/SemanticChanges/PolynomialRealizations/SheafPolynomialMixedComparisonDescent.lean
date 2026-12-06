import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonDescent

/-! # Whole comparisons between generated mixed polynomial objects

## Implementation notes

All four endpoints are generated from their original ordinary descent data.
The original endpoint isomorphisms, arbitrary interpretation representatives,
theory square and native compositors are retained by counit conjugation.
Existing whole comparison descent supplies the global comparison. Fixed
reducts use the original carrier-mark descent and all-test primitive reflection.
A generated model-level QC theorem is shared in compatibility conditions and
consumers; this avoids comparing separately abstracted proof terms inside the
canonical module transition. The original literal square is recovered by an
explicit iff, using proof independence at arbitrary module types.
No new comparison category or interpretation pullback on bounded models is used.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SHIGURE.SemanticChanges

/-- An equality between two indices is preserved by conjugating the whole
square by an independently specified family of actual isomorphisms. -/
private theorem conjugateSquare_sortTransport {C : Type*} [Category C]
    {A B U A₀ B₀ U₀ : C} {J : Type*} (F G : J → C)
    (eA : A₀ ≅ A) (eB : B₀ ≅ B) (eU : U₀ ≅ U) (eV : ∀ s, G s ≅ F s)
    {s t : J} (p : s = t) (H : A ⟶ B) (K : U ⟶ F s) (a : A ⟶ U) (b : B ⟶ F t)
    (square : H ≫ b = (a ≫ K) ≫ eqToHom (congrArg F p)) :
    (eA.hom ≫ H ≫ eB.inv) ≫ (eB.hom ≫ b ≫ (eV t).inv) =
      ((eA.hom ≫ a ≫ eU.inv) ≫ (eU.hom ≫ K ≫ (eV s).inv)) ≫ eqToHom (congrArg G p) := by
  cases p
  simpa only [eqToHom_refl, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun k => eA.hom ≫ k ≫ (eV s).inv) square

section EndpointConjugation
variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
  {A A₀ : SheafPolynomialModel X S m dA} {B B₀ : SheafPolynomialModel X T n dB}
  {a : Interpretation S T}

namespace SheafPolynomialEndpointIso

/-- Replace only the raw isomorphism family of an arbitrary endpoint.
Equality with the original forward maps generates every preservation graph;
the independently declared endpoint models and their Laws remain unchanged. -/
private def replaceOnSort (c : SheafPolynomialEndpointIso a A B)
    (e : ∀ s, A.str.carrier s ≅ B.str.carrier (a.onSort s))
    (same : ∀ s, (e s).hom = (c.onSort s).hom) : SheafPolynomialEndpointIso a A B where
  onSort := e
  preserves := by
    have h : (fun s => (e s).hom) = (fun s => (c.onSort s).hom) := funext same
    exact h.symm ▸ c.preserves

/-- Replacing the raw maps by the same actual maps preserves the entire
original endpoint value, including its inverse maps and all graph proofs. -/
private theorem replaceOnSort_eq (c : SheafPolynomialEndpointIso a A B)
    (e : ∀ s, A.str.carrier s ≅ B.str.carrier (a.onSort s))
    (same : ∀ s, (e s).hom = (c.onSort s).hom) : replaceOnSort c e same = c := by
  apply ext
  funext s
  apply Iso.ext
  exact same s

/-- Original endpoint isomorphisms are transported by the actual endpoint
model counits, retaining the entire arbitrary primitive translation. -/
def conjugateByModelIso (eA : A₀ ≅ A) (eB : B₀ ≅ B) (c : SheafPolynomialEndpointIso a A B) :
    SheafPolynomialEndpointIso a A₀ B₀ where
  onSort s := (sheafPolynomialCarrier s).mapIso eA ≪≫ c.onSort s ≪≫
    ((sheafPolynomialCarrier (a.onSort s)).mapIso eB).symm
  preserves := (SheafPolynomialChange.conjugateByModelIso eA eB c.toChange).preserves

/-- Every original forward and inverse module isomorphism remains in the
transported endpoint comparison at its original interpreted sort. -/
@[simp] theorem conjugateByModelIso_onSort (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (c : SheafPolynomialEndpointIso a A B) (s) :
    (conjugateByModelIso eA eB c).onSort s =
      (sheafPolynomialCarrier s).mapIso eA ≪≫ c.onSort s ≪≫
        ((sheafPolynomialCarrier (a.onSort s)).mapIso eB).symm := rfl

/-- Reading the transported endpoint comparison as a change gives the
same whole conjugated change, including every translated graph condition. -/
@[simp] theorem conjugateByModelIso_toChange (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (c : SheafPolynomialEndpointIso a A B) :
    (conjugateByModelIso eA eB c).toChange =
      SheafPolynomialChange.conjugateByModelIso eA eB c.toChange := rfl

/-- Both directions of the whole native model isomorphism are transported
by the original actual model isomorphisms on every test scheme. -/
theorem conjugateByModelIso_native (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (c : SheafPolynomialEndpointIso a A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    (conjugateByModelIso eA eB c).toNativeModelIso Y g =
      (sheafPolynomialEvaluation Y g).mapIso eA ≪≫ c.toNativeModelIso Y g ≪≫
        (a.pullback.mapIso ((sheafPolynomialEvaluation Y g).mapIso eB)).symm := by
  apply Iso.ext
  change ((SheafPolynomialChange.conjugateByModelIso eA eB c.toChange).toPrimitiveChange Y g).comparison.toModelHom = _
  exact SheafPolynomialChange.conjugateByModelIso_toModelHom eA eB c.toChange Y g

/-- Transporting back recovers the whole independent endpoint comparison,
including the original inverse maps and primitive-preservation proofs. -/
@[simp] theorem conjugateByModelIso_symm (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (c : SheafPolynomialEndpointIso a A B) :
    conjugateByModelIso eA.symm eB.symm (conjugateByModelIso eA eB c) = c := by
  apply ext
  funext s
  apply Iso.ext
  simpa only [conjugateByModelIso_toChange] using
    congrFun (congrArg SheafPolynomialChange.onSort
      (SheafPolynomialChange.conjugateByModelIso_symm eA eB c.toChange)) s

end SheafPolynomialEndpointIso
end EndpointConjugation

section ComparisonConjugation
variable {X : Scheme.{u}} {S T S' T' : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
  [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
  {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
  {dA' : SheafPolynomialDegreeBounds S'.signature} {dB' : SheafPolynomialDegreeBounds T'.signature}
  {A A₀ : SheafPolynomialModel X S m dA} {B B₀ : SheafPolynomialModel X T n dB}
  {A' A'₀ : SheafPolynomialModel X S' m' dA'} {B' B'₀ : SheafPolynomialModel X T' n' dB'}
  {a : Interpretation S S'} {b : Interpretation T T'}
  {i : Interpretation S T} {j : Interpretation S' T'} {α : S ≅ S'} {β : T ≅ T'}
  {ha : Theory.ofInterpretation a = α.hom} {hb : Theory.ofInterpretation b = β.hom}
  {H : SheafPolynomialChange i A B} {K : SheafPolynomialChange j A' B'}
  {q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j}

namespace SheafPolynomialChangeComparison

/-- Four original actual model isomorphisms transport every whole
comparison, preserving the exact α/β/q/κ square and arbitrary changes. -/
def conjugateByModelIso (eA : A₀ ≅ A) (eB : B₀ ≅ B) (eA' : A'₀ ≅ A') (eB' : B'₀ ≅ B')
    (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    SheafPolynomialChangeComparison α β ha hb
      (SheafPolynomialChange.conjugateByModelIso eA eB H)
      (SheafPolynomialChange.conjugateByModelIso eA' eB' K) q :=
  ofRawSquare
    (c.val.1.conjugateByModelIso eA eA', c.val.2.conjugateByModelIso eB eB') (by
      intro s
      exact conjugateSquare_sortTransport B'.str.carrier (B'₀).str.carrier
        ((sheafPolynomialCarrier s).mapIso eA)
        ((sheafPolynomialCarrier (i.onSort s)).mapIso eB)
        ((sheafPolynomialCarrier (a.onSort s)).mapIso eA')
        (fun t => (sheafPolynomialCarrier t).mapIso eB')
        (polynomialComparisonSortEq α β ha hb q s).symm
        (H.onSort s) (K.onSort (a.onSort s)) (c.val.1.onSort s).hom
        (c.val.2.onSort (i.onSort s)).hom (c.rawSquare s))

/-- The source comparison is exactly the original counit-conjugated
isomorphism family; no replacement theory representative is selected. -/
@[simp] theorem conjugateByModelIso_source (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (eA' : A'₀ ≅ A') (eB' : B'₀ ≅ B')
    (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    (conjugateByModelIso eA eB eA' eB' c).val.1 = c.val.1.conjugateByModelIso eA eA' := rfl

/-- The target comparison retains both original inverse module maps and
the original target interpretation representative. -/
@[simp] theorem conjugateByModelIso_target (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (eA' : A'₀ ≅ A') (eB' : B'₀ ≅ B')
    (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    (conjugateByModelIso eA eB eA' eB' c).val.2 = c.val.2.conjugateByModelIso eB eB' := rfl

/-- Applying the inverse actual counits recovers both whole original
endpoint comparisons, including all inverse maps and primitive conditions. -/
theorem conjugateByModelIso_endpoint_roundtrip (eA : A₀ ≅ A) (eB : B₀ ≅ B)
    (eA' : A'₀ ≅ A') (eB' : B'₀ ≅ B')
    (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    (conjugateByModelIso eA.symm eB.symm eA'.symm eB'.symm
      (conjugateByModelIso eA eB eA' eB' c)).val = c.val := by
  apply Prod.ext
  · exact SheafPolynomialEndpointIso.conjugateByModelIso_symm eA eA' c.val.1
  · exact SheafPolynomialEndpointIso.conjugateByModelIso_symm eB eB' c.val.2

end SheafPolynomialChangeComparison
end ComparisonConjugation

section GeneratedComparisons
variable {sigS sigT sigS' sigT' : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  [IsEmpty sigS'.Rel] [IsEmpty sigS'.Partial] [IsEmpty sigT'.Rel] [IsEmpty sigT'.Partial]
  {IS IT IS' IT' : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (ES' : IS' → ActualPolynomialEquation sigS') (ET' : IT' → ActualPolynomialEquation sigT')
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (m' : sigS'.SortType → ℕ) (n' : sigT'.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  (dA' : SheafPolynomialDegreeBounds sigS') (dB' : SheafPolynomialDegreeBounds sigT')
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (DS : FppfPolynomialDescentData (equationTheory ES) m dA cover)
  (DT : FppfPolynomialDescentData (equationTheory ET) n dB cover)
  (DS' : FppfPolynomialDescentData (equationTheory ES') m' dA' cover)
  (DT' : FppfPolynomialDescentData (equationTheory ET') n' dB' cover)
  {a : Interpretation (equationTheory ES) (equationTheory ES')}
  {b : Interpretation (equationTheory ET) (equationTheory ET')}
  (i : Interpretation (equationTheory ES) (equationTheory ET))
  (j : Interpretation (equationTheory ES') (equationTheory ET'))
  (α : equationTheory ES ≅ equationTheory ES') (β : equationTheory ET ≅ equationTheory ET')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
  (L : ∀ r, SheafPolynomialChange i (DS.obj r) (DT.obj r))
  (M : ∀ r, SheafPolynomialChange j (DS'.obj r) (DT'.obj r))
  (compatibleL : PolynomialMixedCompatible ES ET m n dA dB cover DS DT i L)
  (compatibleM : PolynomialMixedCompatible ES' ET' m' n' dA' dB' cover DS' DT' j M)
  (C : ∀ r, SheafPolynomialChangeComparison α β ha hb (L r) (M r) q)

local notation "A₀" => polynomialDescendedModel ES m dA cover DS
local notation "B₀" => polynomialDescendedModel ET n dB cover DT
local notation "A'₀" => polynomialDescendedModel ES' m' dA' cover DS'
local notation "B'₀" => polynomialDescendedModel ET' n' dB' cover DT'
local notation "H₀" => polynomialMixedDescendedChange ES ET m n dA dB cover DS DT i L compatibleL
local notation "K₀" => polynomialMixedDescendedChange ES' ET' m' n' dA' dB' cover DS' DT' j M compatibleM

/-- The original whole local comparisons are conjugated by the four
generated counits, retaining the original theory square and native κ. -/
def polynomialMixedNormalizedLocalComparison (r : cover.I₀) :
    SheafPolynomialChangeComparison α β ha hb
      (polynomialMixedNormalizedLocalChange ES ET m n dA dB cover DS DT i L r)
      (polynomialMixedNormalizedLocalChange ES' ET' m' n' dA' dB' cover DS' DT' j M r) q :=
  SheafPolynomialChangeComparison.conjugateByModelIso
    (polynomialDescendedLocalModelIso ES m dA cover DS r)
    (polynomialDescendedLocalModelIso ET n dB cover DT r)
    (polynomialDescendedLocalModelIso ES' m' dA' cover DS' r)
    (polynomialDescendedLocalModelIso ET' n' dB' cover DT' r) (C r)

/-- The original source endpoint comparison's ordinary transition square
generates the canonical square on the actual generated global endpoints. -/
theorem polynomialMixedNormalizedLocalComparison_source_compatible
    (compatibleSource : PolynomialMixedCompatible ES ES' m m' dA dA' cover DS DS' a
      (fun r => (C r).val.1.toChange))
    (s) {Y : Scheme.{u}} (t : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = t) (hv : v ≫ cover.f l = t) :
    (Scheme.Modules.pullback p).map
        (((polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
          cover DS DT DS' DT' i j α β ha hb q L M C r).val.1.onSort s).hom) ≫
        RealizationFamilies.canonicalModuleTransition cover ((A'₀).str.carrier (a.onSort s))
          ((A'₀).carrierRank (a.onSort s)).1.quasiCoherent t p v hp hv =
      RealizationFamilies.canonicalModuleTransition cover ((A₀).str.carrier s)
          ((A₀).carrierRank s).1.quasiCoherent t p v hp hv ≫
        (Scheme.Modules.pullback v).map
          (((polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
            cover DS DT DS' DT' i j α β ha hb q L M C l).val.1.onSort s).hom) :=
  polynomialMixedNormalizedLocalChange_compatible ES ES' m m' dA dA' cover DS DS' a
    (fun r => (C r).val.1.toChange) compatibleSource s t p v hp hv

/-- The original target transition square similarly generates the whole
canonical target square, without requiring the interpreted changes invertible. -/
theorem polynomialMixedNormalizedLocalComparison_target_compatible
    (compatibleTarget : PolynomialMixedCompatible ET ET' n n' dB dB' cover DT DT' b
      (fun r => (C r).val.2.toChange))
    (s) {Y : Scheme.{u}} (t : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = t) (hv : v ≫ cover.f l = t) :
    (Scheme.Modules.pullback p).map
        (((polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
          cover DS DT DS' DT' i j α β ha hb q L M C r).val.2.onSort s).hom) ≫
        RealizationFamilies.canonicalModuleTransition cover ((B'₀).str.carrier (b.onSort s))
          ((B'₀).carrierRank (b.onSort s)).1.quasiCoherent t p v hp hv =
      RealizationFamilies.canonicalModuleTransition cover ((B₀).str.carrier s)
          ((B₀).carrierRank s).1.quasiCoherent t p v hp hv ≫
        (Scheme.Modules.pullback v).map
          (((polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
            cover DS DT DS' DT' i j α β ha hb q L M C l).val.2.onSort s).hom) :=
  polynomialMixedNormalizedLocalChange_compatible ET ET' n n' dB dB' cover DT DT' b
    (fun r => (C r).val.2.toChange) compatibleTarget s t p v hp hv

variable
  (compatibleSource : PolynomialMixedCompatible ES ES' m m' dA dA' cover DS DS' a
    (fun r => (C r).val.1.toChange))
  (compatibleTarget : PolynomialMixedCompatible ET ET' n n' dB dB' cover DT DT' b
    (fun r => (C r).val.2.toChange))

/-- Whole α/β/q/κ comparisons descend on endpoints generated from the
original four descent data, eliminating any independently chosen global endpoints. -/
def polynomialMixedDescendedComparison :
    SheafPolynomialChangeComparison α β ha hb H₀ K₀ q :=
  Classical.choose (SheafPolynomialChangeComparison.existsUnique_of_fppf cover
    (polynomialMixedNormalizedLocalChange ES ET m n dA dB cover DS DT i L)
    (polynomialMixedNormalizedLocalChange ES' ET' m' n' dA' dB' cover DS' DT' j M)
    (polynomialMixedDescendedChange_onSort ES ET m n dA dB cover DS DT i L compatibleL)
    (polynomialMixedDescendedChange_onSort ES' ET' m' n' dA' dB' cover DS' DT' j M compatibleM)
    (polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M C)
    (polynomialMixedNormalizedLocalComparison_source_compatible ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M C compatibleSource)
    (polynomialMixedNormalizedLocalComparison_target_compatible ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M C compatibleTarget))

/-- The generated global comparison recovers both whole original local
endpoint isomorphism families between the actual four model counits. -/
theorem polynomialMixedDescendedComparison_recovers :
    (∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso
        ((polynomialMixedDescendedComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
          cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C
          compatibleSource compatibleTarget).val.1.onSort s) =
      (polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS DT DS' DT' i j α β ha hb q L M C r).val.1.onSort s) ∧
    (∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso
        ((polynomialMixedDescendedComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
          cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C
          compatibleSource compatibleTarget).val.2.onSort s) =
      (polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS DT DS' DT' i j α β ha hb q L M C r).val.2.onSort s) :=
  (Classical.choose_spec (SheafPolynomialChangeComparison.existsUnique_of_fppf cover
    (polynomialMixedNormalizedLocalChange ES ET m n dA dB cover DS DT i L)
    (polynomialMixedNormalizedLocalChange ES' ET' m' n' dA' dB' cover DS' DT' j M)
    (polynomialMixedDescendedChange_onSort ES ET m n dA dB cover DS DT i L compatibleL)
    (polynomialMixedDescendedChange_onSort ES' ET' m' n' dA' dB' cover DS' DT' j M compatibleM)
    (polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M C)
    (polynomialMixedNormalizedLocalComparison_source_compatible ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M C compatibleSource)
    (polynomialMixedNormalizedLocalComparison_target_compatible ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M C compatibleTarget))).1

local notation "c₀" => polynomialMixedDescendedComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
  cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget
local notation "C₀" => polynomialMixedNormalizedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
  cover DS DT DS' DT' i j α β ha hb q L M C

/-- The global comparison is unique among all whole comparisons retaining
the original recovered source and target isomorphisms on every cover member. -/
theorem polynomialMixedDescendedComparison_unique
    (c : SheafPolynomialChangeComparison α β ha hb H₀ K₀ q)
    (rs : ∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso (c.val.1.onSort s) = (C₀ r).val.1.onSort s)
    (rt : ∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso (c.val.2.onSort s) = (C₀ r).val.2.onSort s) :
    c = c₀ := by
  have recover := polynomialMixedDescendedComparison_recovers ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget
  apply SheafPolynomialChangeComparison.ext
  apply Prod.ext
  · apply SheafPolynomialEndpointIso.ext
    funext s
    apply Iso.ext
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
      ((A₀).carrierRank s).1.quasiCoherent ((A'₀).carrierRank (a.onSort s)).1.quasiCoherent
    intro r
    exact congrArg Iso.hom ((rs r s).trans (recover.1 r s).symm)
  · apply SheafPolynomialEndpointIso.ext
    funext s
    apply Iso.ext
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
      ((B₀).carrierRank s).1.quasiCoherent ((B'₀).carrierRank (b.onSort s)).1.quasiCoherent
    intro r
    exact congrArg Iso.hom ((rt r s).trans (recover.2 r s).symm)

/-- Every original whole source model isomorphism is recovered between
the actual generated test counits, including its inverse and translated graphs. -/
theorem polynomialMixedDescendedComparison_original_source_native
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    (c₀).val.1.toNativeModelIso Y (g ≫ cover.f r) =
      polynomialMixedLocalTestIso ES m dA cover DS r Y g ≪≫ (C r).val.1.toNativeModelIso Y g ≪≫
        (a.pullback.mapIso (polynomialMixedLocalTestIso ES' m' dA' cover DS' r Y g)).symm := by
  have recover := polynomialMixedDescendedComparison_recovers ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget
  rw [SheafPolynomialEndpointIso.nativeIso_recovery (c₀).val.1 (cover.f r) (C₀ r).val.1
    (recover.1 r) Y g]
  simp only [SheafPolynomialEndpointIso.transportedNativeIso, polynomialMixedNormalizedLocalComparison,
    SheafPolynomialChangeComparison.conjugateByModelIso_source,
    SheafPolynomialEndpointIso.conjugateByModelIso_native, polynomialMixedLocalTestIso,
    CategoryTheory.Functor.mapIso_trans, CategoryTheory.Functor.mapIso_symm,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- The whole original target model isomorphism is likewise recovered,
without any invertibility assumption on either interpreted change. -/
theorem polynomialMixedDescendedComparison_original_target_native
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    (c₀).val.2.toNativeModelIso Y (g ≫ cover.f r) =
      polynomialMixedLocalTestIso ET n dB cover DT r Y g ≪≫ (C r).val.2.toNativeModelIso Y g ≪≫
        (b.pullback.mapIso (polynomialMixedLocalTestIso ET' n' dB' cover DT' r Y g)).symm := by
  have recover := polynomialMixedDescendedComparison_recovers ES ET ES' ET' m n m' n' dA dB dA' dB'
    cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget
  rw [SheafPolynomialEndpointIso.nativeIso_recovery (c₀).val.2 (cover.f r) (C₀ r).val.2
    (recover.2 r) Y g]
  simp only [SheafPolynomialEndpointIso.transportedNativeIso, polynomialMixedNormalizedLocalComparison,
    SheafPolynomialChangeComparison.conjugateByModelIso_target,
    SheafPolynomialEndpointIso.conjugateByModelIso_native, polynomialMixedLocalTestIso,
    CategoryTheory.Functor.mapIso_trans, CategoryTheory.Functor.mapIso_symm,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

/-- The complete original α/β/model dependent sum on a local test,
transported by the four generated counits and the original quotient comparisons. -/
def polynomialMixedOriginalEndpointData (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    SetTotalComparisonData (TotalModel.ofModel (equationTheory ES) ((A₀).toModel Y (g ≫ cover.f r)))
      (TotalModel.ofModel (equationTheory ET) ((B₀).toModel Y (g ≫ cover.f r)))
      (TotalModel.ofModel (equationTheory ES') ((A'₀).toModel Y (g ≫ cover.f r)))
      (TotalModel.ofModel (equationTheory ET') ((B'₀).toModel Y (g ≫ cover.f r))) :=
  ⟨α, β,
    (polynomialMixedLocalTestIso ES m dA cover DS r Y g ≪≫ (C r).val.1.toNativeModelIso Y g ≪≫
      (a.pullback.mapIso (polynomialMixedLocalTestIso ES' m' dA' cover DS' r Y g)).symm) ≪≫
      eqToIso (polynomialRepresentativeModelEq α.hom a ha ((A'₀).toModel Y (g ≫ cover.f r))),
    (polynomialMixedLocalTestIso ET n dB cover DT r Y g ≪≫ (C r).val.2.toNativeModelIso Y g ≪≫
      (b.pullback.mapIso (polynomialMixedLocalTestIso ET' n' dB' cover DT' r Y g)).symm) ≪≫
      eqToIso (polynomialRepresentativeModelEq β.hom b hb ((B'₀).toModel Y (g ≫ cover.f r)))⟩

/-- Reading the global comparison recovers the entire original dependent
native endpoint sum, preserving both original theory isomorphisms and κ. -/
theorem polynomialMixedDescendedComparison_original_endpointData
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    polynomialComparisonTestData α β ha hb (c₀).val Y (g ≫ cover.f r) =
      polynomialMixedOriginalEndpointData ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS DT DS' DT' i j α β ha hb q L M C r Y g := by
  dsimp only [polynomialComparisonTestData, SheafPolynomialEndpointIso.toTheoryNativeIso,
    polynomialMixedOriginalEndpointData]
  rw [polynomialMixedDescendedComparison_original_source_native,
    polynomialMixedDescendedComparison_original_target_native]

/-- Reverse whole-arrow classification returns the original local native
comparison sum, rather than only an image of its forward state functions. -/
theorem polynomialMixedDescendedComparison_original_arrowIso
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    ((setTotalComparisonArrowIsoEquiv _ _).symm ((c₀).toArrowIso Y (g ≫ cover.f r))).val =
      polynomialMixedOriginalEndpointData ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS DT DS' DT' i j α β ha hb q L M C r Y g :=
  ((c₀).toArrowIso_endpointData Y (g ≫ cover.f r)).trans
    (polynomialMixedDescendedComparison_original_endpointData ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget r Y g)

/-- Both inverse native state arrows recover the original complete local
comparison, including all dependent theory and model transports. -/
theorem polynomialMixedDescendedComparison_original_inverse
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    HEq (((setTotalComparisonArrowIsoEquiv _ _).symm ((c₀).toArrowIso Y (g ≫ cover.f r))).val).2.2.1.inv
      (polynomialMixedOriginalEndpointData ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS DT DS' DT' i j α β ha hb q L M C r Y g).2.2.1.inv ∧
    HEq (((setTotalComparisonArrowIsoEquiv _ _).symm ((c₀).toArrowIso Y (g ≫ cover.f r))).val).2.2.2.inv
      (polynomialMixedOriginalEndpointData ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS DT DS' DT' i j α β ha hb q L M C r Y g).2.2.2.inv := by
  have inverseTransport {X₀ X₁ Y₀ Y₁ : TotalModel.{u}}
      {d e : SetTotalComparisonData X₀ X₁ Y₀ Y₁} (h : d = e) :
      HEq d.2.2.1.inv e.2.2.1.inv ∧ HEq d.2.2.2.inv e.2.2.2.inv := by
    cases h
    exact ⟨HEq.rfl, HEq.rfl⟩
  exact inverseTransport
    (polynomialMixedDescendedComparison_original_arrowIso ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM C compatibleSource compatibleTarget r Y g)

end GeneratedComparisons

/-- The carrier functor reads an actual whole model arrow by its raw map.
This abstract readout avoids reducing concrete descended model isomorphisms. -/
private theorem carrier_functor_map {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    {A B : SheafPolynomialModel X T rank d} (s : T.signature.SortType) (H : A ⟶ B) :
    (sheafPolynomialCarrier (X := X) (T := T) (n := rank) (d := d) s).map H = H.onSort s := rfl

/-- The fixed model itself generates its carrier's quasi-coherence.
All arguments are variables when this theorem is used inside a predicate,
so nested-proof abstraction retains this same opaque proof head. -/
private theorem fixedReduct_modelQC {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {rank : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (F : SheafPolynomialModel X T rank d) (s : T.signature.SortType) :
    IsQuasiCoherentModule (F.str.carrier s) := (F.carrierRank s).1.quasiCoherent

/-- Canonical transitions depend on the module, not on its chosen QC
proof. Equality transport is established once at arbitrary module types. -/
private theorem fixedReduct_transitionQC {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (M : X.Modules) (h h' : IsQuasiCoherentModule M) (q : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q) :
    RealizationFamilies.canonicalModuleTransition cover M h q p v hp hv =
      RealizationFamilies.canonicalModuleTransition cover M h' q p v hp hv :=
  congrArg (fun proof : IsQuasiCoherentModule M =>
    RealizationFamilies.canonicalModuleTransition cover M proof q p v hp hv) (Subsingleton.elim h h')

/-- Inverting the two actual endpoint isomorphisms reverses an ordinary
square in any category. This proof is independent of all model carriers. -/
private theorem fixedReduct_inverse_square {𝒜 : Type*} [Category 𝒜]
    {A B U V : 𝒜} (u : A ≅ B) (v : U ≅ V) (a : A ⟶ U) (b : B ⟶ V)
    (h : u.hom ≫ b = a ≫ v.hom) : u.inv ≫ a = b ≫ v.inv := by
  apply (cancel_epi u.hom).1
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun k : A ⟶ V => k ≫ v.inv) h.symm

/-- A replacement transition with the same whole arrow preserves the
inverse square. Both cancellation and equality transport take place in an
arbitrary category before the original polynomial data are instantiated. -/
private theorem fixedReduct_inverse_square_transition {𝒜 : Type*} [Category 𝒜]
    {A B U V : 𝒜} (u : A ≅ B) (v : U ≅ V) (a : A ⟶ U) (b b' : B ⟶ V)
    (square : u.hom ≫ b = a ≫ v.hom) (transition : b' = b) :
    u.inv ≫ a = b' ≫ v.inv :=
  (fixedReduct_inverse_square u v a b square).trans
    (congrArg (fun k : B ⟶ V => k ≫ v.inv) transition.symm)

section FixedReduct
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation U (equationTheory E))
  (C : ∀ r, SheafPolynomialEndpointIso a (F.pullback (cover.f r)) (D.obj r))

/-- The original actual model-isomorphism construction supplies all native
primitive preservation for a normalized fixed reduct. -/
private def polynomialMixedNormalizedFixedReductOld (r : cover.I₀) :
    SheafPolynomialEndpointIso a (F.pullback (cover.f r))
      ((polynomialDescendedModel E rank d cover D).pullback (cover.f r)) :=
  SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl _)
    (polynomialDescendedLocalModelIso E rank d cover D r) (C r)

/-- The original model-isomorphism construction reads the specified actual
sheaf iso followed by the inverse carrier counit, at every original sort. -/
private theorem polynomialMixedNormalizedFixedReductOld_hom (r : cover.I₀) (s : U.signature.SortType) :
    ((polynomialMixedNormalizedFixedReductOld E rank d cover D F a C r).onSort s).hom =
      ((C r).onSort s).hom ≫ (polynomialDescendedLocalCarrierIso E rank d cover D r (a.onSort s)).inv := by
  simp only [polynomialMixedNormalizedFixedReductOld, SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
    Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
    Iso.refl_hom, carrier_functor_map, sheafPolynomial_id_onSort,
    polynomialDescendedLocalModelIso_inv_onSort, Category.id_comp]

/-- The normalized fixed reduct retains only the direct original carrier
isos and inverse carrier counits in its data. All primitive preservation is
generated from the original actual model-isomorphism construction. -/
def polynomialMixedNormalizedFixedReduct (r : cover.I₀) :
    SheafPolynomialEndpointIso a (F.pullback (cover.f r))
      ((polynomialDescendedModel E rank d cover D).pullback (cover.f r)) where
  onSort s := (C r).onSort s ≪≫ (polynomialDescendedLocalCarrierIso E rank d cover D r (a.onSort s)).symm
  preserves := (SheafPolynomialEndpointIso.replaceOnSort
    (polynomialMixedNormalizedFixedReductOld E rank d cover D F a C r)
    (fun s : U.signature.SortType => (C r).onSort s ≪≫
      (polynomialDescendedLocalCarrierIso E rank d cover D r (a.onSort s)).symm)
    (fun s => (polynomialMixedNormalizedFixedReductOld_hom E rank d cover D F a C r s).symm)).preserves

/-- The direct-carrier normalization is the same whole endpoint as the
original actual model-isomorphism construction, including both native inverses. -/
theorem polynomialMixedNormalizedFixedReduct_eq_conjugate (r : cover.I₀) :
    polynomialMixedNormalizedFixedReduct E rank d cover D F a C r =
      SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl (F.pullback (cover.f r)))
        (polynomialDescendedLocalModelIso E rank d cover D r) (C r) :=
  SheafPolynomialEndpointIso.replaceOnSort_eq
    (polynomialMixedNormalizedFixedReductOld E rank d cover D F a C r)
    (fun s : U.signature.SortType => (C r).onSort s ≪≫
      (polynomialDescendedLocalCarrierIso E rank d cover D r (a.onSort s)).symm)
    (fun s => (polynomialMixedNormalizedFixedReductOld_hom E rank d cover D F a C r s).symm)

/-- Reading the normalized raw map uses only the original module iso and
carrier counit, without unfolding any whole model isomorphism or Law field. -/
private theorem polynomialMixedNormalizedFixedReduct_hom (r : cover.I₀) (s : U.signature.SortType) :
    ((polynomialMixedNormalizedFixedReduct E rank d cover D F a C r).onSort s).hom =
      ((C r).onSort s).hom ≫ (polynomialDescendedLocalCarrierIso E rank d cover D r (a.onSort s)).inv := rfl

/-- Ordinary fixed-reduct compatibility is the original transition square
between the given fixed model and the original endpoint descent datum. -/
def PolynomialFixedReductCompatible : Prop :=
  ∀ (s : U.signature.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q),
    (Scheme.Modules.pullback p).map ((C r).onSort s).hom ≫
        (D.hom q p v hp hv).onSort (a.onSort s) =
      RealizationFamilies.canonicalModuleTransition cover (F.str.carrier s)
          (fixedReduct_modelQC F s) q p v hp hv ≫
        (Scheme.Modules.pullback v).map ((C l).onSort s).hom

/-- Sharing the generated QC head preserves exactly the original literal
ordinary condition; both directions use the same original C and D squares. -/
theorem polynomialFixedReductCompatible_iff_original :
    PolynomialFixedReductCompatible E rank d cover D F a C ↔
      ∀ (s : U.signature.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
        (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
        (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q),
        (Scheme.Modules.pullback p).map ((C r).onSort s).hom ≫
            (D.hom q p v hp hv).onSort (a.onSort s) =
          RealizationFamilies.canonicalModuleTransition cover (F.str.carrier s)
              (F.carrierRank s).1.quasiCoherent q p v hp hv ≫
            (Scheme.Modules.pullback v).map ((C l).onSort s).hom := by
  constructor
  · intro h s Y q r l p v hp hv
    exact (h s (Y := Y) q (r := r) (l := l) p v hp hv).trans
      (congrArg (fun t => t ≫ (Scheme.Modules.pullback v).map ((C l).onSort s).hom)
        (fixedReduct_transitionQC cover (F.str.carrier s) (fixedReduct_modelQC F s)
          (F.carrierRank s).1.quasiCoherent q p v hp hv))
  · intro h s Y q r l p v hp hv
    exact (h s (Y := Y) q (r := r) (l := l) p v hp hv).trans
      (congrArg (fun t => t ≫ (Scheme.Modules.pullback v).map ((C l).onSort s).hom)
        (fixedReduct_transitionQC cover (F.str.carrier s) (F.carrierRank s).1.quasiCoherent
          (fixedReduct_modelQC F s) q p v hp hv))

/-- The original inverse carrier isomorphisms, declared at the literal
module-sheaf types before applying any fixed-mark compatibility predicate. -/
private def polynomialMixedFixedReductLocalMark (s : U.signature.SortType) :
    ∀ r : cover.I₀, (D.obj r).str.carrier (a.onSort s) ≅
      (Scheme.Modules.pullback (cover.f r)).obj (F.str.carrier s) :=
  fun r => ((C r).onSort s).symm

/-- The explicitly typed local mark retains each entire original inverse
carrier iso, including both its forward and inverse maps. -/
private theorem polynomialMixedFixedReductLocalMark_eq (s : U.signature.SortType) (r : cover.I₀) :
    polynomialMixedFixedReductLocalMark E rank d cover D F a C s r = ((C r).onSort s).symm := rfl

/-- Reversing each original endpoint iso turns its original ordinary
square into the fixed-mark compatibility already consumed by module descent.
The inverse square and transition replacement use one abstract proof constant. -/
private theorem polynomialMixedFixedReduct_markCompatible
    (compatible : PolynomialFixedReductCompatible E rank d cover D F a C)
    (s : U.signature.SortType) :
    PolynomialFixedMarkCompatible E rank d cover D (a.onSort s) (F.str.carrier s)
      (fixedReduct_modelQC F s)
      (polynomialMixedFixedReductLocalMark E rank d cover D F a C s) :=
  fun {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q) =>
    let P : Y.Modules := (Scheme.Modules.pullback p).obj
      ((Scheme.Modules.pullback (cover.f r)).obj (F.str.carrier s))
    let Q : Y.Modules := (Scheme.Modules.pullback p).obj ((D.obj r).str.carrier (a.onSort s))
    let R : Y.Modules := (Scheme.Modules.pullback v).obj
      ((Scheme.Modules.pullback (cover.f l)).obj (F.str.carrier s))
    let S : Y.Modules := (Scheme.Modules.pullback v).obj ((D.obj l).str.carrier (a.onSort s))
    let er : P ≅ Q := (Scheme.Modules.pullback p).mapIso
      (X := (Scheme.Modules.pullback (cover.f r)).obj (F.str.carrier s))
      (Y := (D.obj r).str.carrier (a.onSort s)) ((C r).onSort s)
    let el : R ≅ S := (Scheme.Modules.pullback v).mapIso
      (X := (Scheme.Modules.pullback (cover.f l)).obj (F.str.carrier s))
      (Y := (D.obj l).str.carrier (a.onSort s)) ((C l).onSort s)
    let f : P ⟶ R := RealizationFamilies.canonicalModuleTransition (X := X) (Y := Y)
      cover (F.str.carrier s) (fixedReduct_modelQC F s) q (i := r) (j := l) p v hp hv
    let t : Q ⟶ S := (D.hom q p v hp hv).onSort (a.onSort s)
    let h : er.hom ≫ t = f ≫ el.hom := compatible s (Y := Y) q (r := r) (l := l) p v hp hv
    let t' : Q ⟶ S :=
      ((polynomialCarrierDescentData (X := X) (equationTheory E) rank d cover D
        (a.onSort s)).hom q p v hp hv).hom
    let ht : t' = t := polynomialCarrierDescentData_hom (X := X)
      (equationTheory E) rank d cover D (Y := Y) q (i := r) (j := l) p v hp hv (a.onSort s)
    @fixedReduct_inverse_square_transition Y.Modules (inferInstance : Category Y.Modules)
      P Q R S er el f t t' h ht

/-- All original locally fixed primitive graphs generate a unique global
whole fixed-reduct comparison. The fixed source is the original model itself,
and no equality of its rank labels with the endpoint's labels is required. -/
theorem polynomialMixedFixedReduct_existsUnique
    (compatible : PolynomialFixedReductCompatible E rank d cover D F a C) :
    ∃! c : SheafPolynomialEndpointIso a F (polynomialDescendedModel E rank d cover D),
      ∀ (r : cover.I₀) (s : U.signature.SortType), (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) =
        (polynomialMixedNormalizedFixedReduct E rank d cover D F a C r).onSort s := by
  let markCompatible : ∀ s : U.signature.SortType,
      PolynomialFixedMarkCompatible E rank d cover D (a.onSort s) (F.str.carrier s)
        (fixedReduct_modelQC F s) (polynomialMixedFixedReductLocalMark E rank d cover D F a C s) :=
    fun s => polynomialMixedFixedReduct_markCompatible E rank d cover D F a C compatible s
  let e : ∀ s : U.signature.SortType,
      F.str.carrier s ≅ (polynomialDescendedModel E rank d cover D).str.carrier (a.onSort s) :=
    fun s => (polynomialMixedFixedCarrierMark E rank d cover D (a.onSort s) (F.str.carrier s)
      (fixedReduct_modelQC F s) (polynomialMixedFixedReductLocalMark E rank d cover D F a C s) (markCompatible s)).symm
  have recovery (r : cover.I₀) (s : U.signature.SortType) :
      (Scheme.Modules.pullback (cover.f r)).mapIso (e s) =
        (polynomialMixedNormalizedFixedReduct E rank d cover D F a C r).onSort s := by
    have h := polynomialMixedFixedCarrierMark_recovers E rank d cover D (a.onSort s) (F.str.carrier s)
      (fixedReduct_modelQC F s) (polynomialMixedFixedReductLocalMark E rank d cover D F a C s) (markCompatible s) r
    simpa only [e, CategoryTheory.Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq] using
      congrArg Iso.symm h
  let H : SheafPolynomialChange a F (polynomialDescendedModel E rank d cover D) :=
    SheafPolynomialChange.ofFppfLocal cover (fun s => (e s).hom)
      (fun r => (polynomialMixedNormalizedFixedReduct E rank d cover D F a C r).toChange)
      (fun r s => congrArg Iso.hom (recovery r s))
  let c : SheafPolynomialEndpointIso a F (polynomialDescendedModel E rank d cover D) :=
    ⟨e, H.preserves⟩
  refine ⟨c, recovery, ?_⟩
  intro k hk
  apply SheafPolynomialEndpointIso.ext
  funext s
  apply Iso.ext
  apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover (fixedReduct_modelQC F s)
    ((polynomialDescendedModel E rank d cover D).carrierRank (a.onSort s)).1.quasiCoherent
  intro r
  exact (congrArg Iso.hom (hk r s)).trans (congrArg Iso.hom (recovery r s)).symm

/-- Every original local fixed carrier iso, including its inverse, is
recovered after the actual generated counit. Its whole primitive conditions
are supplied by the generated global endpoint comparison. -/
theorem polynomialMixedFixedReduct_original_recovers
    (c : SheafPolynomialEndpointIso a F (polynomialDescendedModel E rank d cover D))
    (recovers : ∀ (r : cover.I₀) (s : U.signature.SortType), (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) =
      (polynomialMixedNormalizedFixedReduct E rank d cover D F a C r).onSort s)
    (r : cover.I₀) (s : U.signature.SortType) :
    (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) ≪≫
        polynomialDescendedLocalCarrierIso E rank d cover D r (a.onSort s) = (C r).onSort s := by
  rw [recovers r s]
  apply Iso.ext
  rw [Iso.trans_hom, polynomialMixedNormalizedFixedReduct_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The full original fixed native model iso, with every primitive graph
and its inverse, is recovered on all further tests through the generated model counit. -/
theorem polynomialMixedFixedReduct_original_native
    (c : SheafPolynomialEndpointIso a F (polynomialDescendedModel E rank d cover D))
    (recovers : ∀ (r : cover.I₀) (s : U.signature.SortType), (Scheme.Modules.pullback (cover.f r)).mapIso (c.onSort s) =
      (polynomialMixedNormalizedFixedReduct E rank d cover D F a C r).onSort s)
    (r : cover.I₀) (Y : Scheme.{u}) (g : Y ⟶ cover.X r) :
    c.toNativeModelIso Y (g ≫ cover.f r) =
      (F.pullbackTestModelIso (cover.f r) Y g).symm ≪≫ (C r).toNativeModelIso Y g ≪≫
        (a.pullback.mapIso (polynomialMixedLocalTestIso E rank d cover D r Y g)).symm := by
  rw [SheafPolynomialEndpointIso.nativeIso_recovery c (cover.f r)
    (polynomialMixedNormalizedFixedReduct E rank d cover D F a C r) (recovers r) Y g]
  simp only [SheafPolynomialEndpointIso.transportedNativeIso, polynomialMixedNormalizedFixedReduct_eq_conjugate,
    SheafPolynomialEndpointIso.conjugateByModelIso_native, polynomialMixedLocalTestIso,
    CategoryTheory.Functor.mapIso_refl, Iso.refl_trans, CategoryTheory.Functor.mapIso_trans,
    CategoryTheory.Functor.mapIso_symm, Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc]

end FixedReduct
end SHIGURE.PolynomialRealizations
