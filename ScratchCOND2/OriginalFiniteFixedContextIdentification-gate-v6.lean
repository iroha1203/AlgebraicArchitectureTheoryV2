import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextModels
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # Name the same original fixed model without a new model input

Only original required-Law names acquire their canonical declaration role.
Natural operations, every prescribed rank and every coefficient-algebra value
are unchanged. The finite source is identified with its existing CAN1 naming.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialSupportedTerminals

/-- Canonical names for the original required Laws of an arbitrary fixed
polynomial theory. No finite/degree/rank condition is added to that theory. -/
def requiredPresentation (T : Theory.{u}) : PrimitivePresentation.{u} where
  signature := T.signature
  laws := ⟨T.LawName, T.law, fun _ => .required⟩
  derived _ h := by cases h

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- Canonical Law naming has the identical original relation signature. -/
local instance requiredRelationEmpty :
    IsEmpty (requiredPresentation T).theory.signature.Rel :=
  inferInstanceAs (IsEmpty T.signature.Rel)

/-- Canonical Law naming has the identical original partial signature. -/
local instance requiredPartialEmpty :
    IsEmpty (requiredPresentation T).theory.signature.Partial :=
  inferInstanceAs (IsEmpty T.signature.Partial)

/-- The same independent original fixed model satisfies its canonically
named required Laws by the same original Law proofs, on every algebra. -/
def namedModel (A : NaturalModel R T rank) :
    NaturalModel R (requiredPresentation T).theory rank :=
  ⟨A.val, fun K _ _ l => A.property K l.val⟩

/-- The fixed model's complete natural structure, not only coordinates or
its selected state maps, is preserved literally by naming. -/
theorem namedModel_val (A : NaturalModel R T rank) :
    (namedModel A).val = A.val := rfl

/-- A bare original fixed endpoint supplies its named model internally.
Its original sigma-rank family is preserved, including zero ranks. -/
def namedFixed (a : ModelGroupoid (TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R))) :
    NaturalModels R (requiredPresentation a.of.base.obj).theory :=
  ⟨a.of.fiber.1, namedModel (T := a.of.base.obj) a.of.fiber.2⟩

section ActualFiniteSource
variable {k : Type u} [CommRing k] [Algebra k R]
  (P : PolynomialDiagramSpec k) (D : SemanticDiagram P R) (v : P.shape.Vertex)

/-- Reuse the original finite source's empty relation family. -/
local instance finiteSourceRel : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v

/-- Reuse the original finite source's empty partial-operation family. -/
local instance finiteSourcePartial : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- This naming is exactly the existing CAN1 diagram presentation; no new
presentation or ambient model is substituted for the finite producer. -/
theorem requiredPresentation_diagram :
    requiredPresentation (P.theory v) = diagramPresentation P v := rfl

/-- Actual independent finite vertex models use the existing CAN1 ambient
naming with the same complete structure and original Law proof labels. -/
theorem namedModel_diagramAmbient :
    namedModel (D.models v) = diagramAmbientModel D v := rfl

end ActualFiniteSource
end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
attribute [local instance] requiredRelationEmpty requiredPartialEmpty

/-- Relabel original required leaves with the existing CAN1 recursor;
every original structural/graph/rename node and sequent is preserved. -/
def namedDerivation {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (d : Derivation T p q) :
    Derivation (requiredPresentation T).theory p q :=
  reindexDerivationCore T.law (requiredPresentation T).theory.law
    (fun l => ⟨l, rfl⟩) (fun _ => rfl) d

/-- The same original interpretation acquires canonical required-Law
names at its endpoints, including the arbitrary original fixed theory. -/
def namedInterpretation {S T : Theory.{u}} (I : Interpretation S T) :
    Interpretation (requiredPresentation S).theory (requiredPresentation T).theory where
  onSort := I.onSort
  translation := I.translation
  total op := namedDerivation (I.total op)
  quantity op := namedDerivation (I.quantity op)
  partialDefined op := namedDerivation (I.partialDefined op)
  definedPartial op := namedDerivation (I.definedPartial op)
  preserves l := namedDerivation (I.preserves l.val)

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Canonical naming keeps the same original all-algebra primitive map.
No new state, basis/rank equality or preservation certificate is supplied. -/
def namedPrimitiveChange (I : Interpretation S T)
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {A : NaturalModel R S m} {B : NaturalModel R T n}
    (H : NaturalLinearPrimitiveChange I A B) :
    NaturalLinearPrimitiveChange (namedInterpretation I) (namedModel A) (namedModel B) :=
  ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- Forward and inverse maps both retain their original complete state
families; this lemma applies independently to each original Iso direction. -/
theorem namedPrimitiveChange_val (I : Interpretation S T)
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {A : NaturalModel R S m} {B : NaturalModel R T n}
    (H : NaturalLinearPrimitiveChange I A B) :
    (namedPrimitiveChange I H).val = H.val := rfl

section ActualFiniteInterpretations
variable {k : Type u} [CommRing k] [Algebra k R]
  {P Q : PolynomialDiagramSpec k} {v : P.shape.Vertex} {w : Q.shape.Vertex}

/-- Reuse the actual source finite signature's empty relation family. -/
local instance originalSourceRel : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
/-- Reuse the actual source finite signature's empty partial family. -/
local instance originalSourcePartial : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v
/-- Reuse the actual target finite signature's empty relation family. -/
local instance originalTargetRel : IsEmpty (Q.theory w).signature.Rel := Q.relationEmpty w
/-- Reuse the actual target finite signature's empty partial family. -/
local instance originalTargetPartial : IsEmpty (Q.theory w).signature.Partial := Q.partialEmpty w

/-- At the finite producer, the general original naming is exactly CAN1's
existing original interpretation, not a second semantic interpretation. -/
theorem namedInterpretation_crossDiagram (I : Interpretation (P.theory v) (Q.theory w)) :
    namedInterpretation I = crossDiagramInterpretation I := rfl

/-- Actual independent finite diagram H values use the same existing CAN1
ambient reader while the general naming also covers arbitrary fixed targets. -/
theorem namedPrimitiveChange_crossDiagram
    (I : Interpretation (P.theory v) (Q.theory w))
    (D : SemanticDiagram P R) (E : SemanticDiagram Q R)
    (H : NaturalLinearPrimitiveChange I (D.models v) (E.models w)) :
    namedPrimitiveChange I H = crossDiagramAmbientChange I D E H := rfl

end ActualFiniteInterpretations
end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates PolynomialSupportedTerminals
attribute [local instance] requiredRelationEmpty requiredPartialEmpty

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Canonical required-Law naming is a functor on every independent model
and every original all-algebra linear map, with arbitrary endpoint ranks. -/
def namingFunctor : NaturalModels R T ⥤ NaturalModels R (requiredPresentation T).theory where
  obj A := ⟨A.1, namedModel A.2⟩
  map f := ⟨f.val, f.property⟩
  map_id A := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl
  map_comp f g := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl

/-- Naming retains every original rectangular matrix component. -/
theorem namingFunctor_map_apply {A B : NaturalModels R T} (f : A ⟶ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : T.signature.SortType)
    (x : Fin (A.1 s) → K) :
    ((namingFunctor (R := R) (T := T)).map f).val.app K s x = f.val.app K s x := rfl

/-- The same required leaves recover the original model on every algebra;
this removes only the canonical role tags, not any primitive or Law. -/
def unnameModel {rank : T.signature.SortType → ℕ}
    (A : NaturalModel R (requiredPresentation T).theory rank) : NaturalModel R T rank :=
  ⟨A.val, fun K _ _ l => A.property K ⟨l, rfl⟩⟩

/-- The inverse naming functor keeps all original maps and arbitrary ranks. -/
def unnameFunctor : NaturalModels R (requiredPresentation T).theory ⥤ NaturalModels R T where
  obj A := ⟨A.1, unnameModel A.2⟩
  map f := ⟨f.val, f.property⟩
  map_id A := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl
  map_comp f g := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl

/-- Canonical naming is an actual equivalence of the original independent
model categories; no caller-supplied model equivalence is required. -/
def namingEquivalence : NaturalModels R T ≌ NaturalModels R (requiredPresentation T).theory where
  functor := namingFunctor
  inverse := unnameFunctor
  unitIso := NatIso.ofComponents (fun A => eqToIso (by
    apply Sigma.ext rfl
    exact heq_of_eq (Subtype.ext rfl))) (by
      intro A B f
      apply NaturalModels.hom_ext
      intro K inst alg s x
      simp only [NaturalModels.comp_apply, NaturalModels.eqToHom_apply, cast_eq]
      rfl)
  counitIso := NatIso.ofComponents (fun A => eqToIso (by
    apply Sigma.ext rfl
    exact heq_of_eq (Subtype.ext rfl))) (by
      intro A B f
      apply NaturalModels.hom_ext
      intro K inst alg s x
      simp only [NaturalModels.comp_apply, NaturalModels.eqToHom_apply, cast_eq]
      rfl)

end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations SemanticChanges
attribute [local instance] requiredRelationEmpty requiredPartialEmpty

variable {R : Type u} [CommRing R] {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Original interpretation pullback commutes with canonical Law naming
on complete independent models and every original map. -/
theorem namingFunctor_pullback (I : Interpretation S T) :
    interpretationPullbackFunctor (R := R) I ⋙ namingFunctor =
      namingFunctor ⋙ interpretationPullbackFunctor (namedInterpretation I) := by
  refine CategoryTheory.Functor.ext (fun A => ?_) ?_
  · apply Sigma.ext rfl
    exact heq_of_eq (Subtype.ext rfl)
  · intro A B f
    apply NaturalModels.hom_ext
    intro K inst alg s x
    simp only [Functor.comp_map, NaturalModels.comp_apply,
      NaturalModels.eqToHom_apply, cast_eq]
    rfl

/-- Name the same original fixed identification. Both directions are the
images of the original Iso, followed only by the proved Law-name readout.
No equality of the two original endpoint rank families is assumed. -/
def namedFixedIdentification (I : Interpretation S T)
    (A : NaturalModels R S) (a : NaturalModels R T)
    (alpha : A ≅ (interpretationPullbackFunctor I).obj a) :
    (namingFunctor.obj A) ≅
      (interpretationPullbackFunctor (namedInterpretation I)).obj (namingFunctor.obj a) :=
  namingFunctor.mapIso alpha ≪≫ eqToIso (Functor.congr_obj (namingFunctor_pullback I) a)

end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges PolynomialSupportedTerminals

variable {P : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {R : Type u} [CommRing R] (U : DeclarationContext P)

/-- Select the original natural model on its retained names, keeping its
original rank at every retained sort and all selected required Laws. -/
def selectedOriginalModel (A : NaturalModels R P.theory) :
    NaturalModels R (Selected.theory U) :=
  ⟨A.1 ∘ Subtype.val, ambientModelSelect A.2 U⟩

/-- Restrict an arbitrary-rank original map by the existing named native
structure-map restriction. Primitive preservation comes from that map,
not from an extra support or native-image premise. -/
def selectedOriginalHom {A B : NaturalModels R P.theory} (f : A ⟶ B) :
    selectedOriginalModel U A ⟶ selectedOriginalModel U B :=
  NaturalModels.homOfNative (fun s => f.val s.val)
    (fun K _ _ => ObjectProperty.homMk
      (cast (congrArg₂ StructureMap
        (A.2.val.toStructure_restrict (Selected.names U) K).symm
        (B.2.val.toStructure_restrict (Selected.names U) K).symm)
        ((Selected.names U).restrictStructureMap (f.realModelHom K).hom)))
    (fun K _ _ s x => by
      change (cast (congrArg₂ StructureMap
        (A.2.val.toStructure_restrict (Selected.names U) K).symm
        (B.2.val.toStructure_restrict (Selected.names U) K).symm)
        ((Selected.names U).restrictStructureMap (f.realModelHom K).hom)).onSort s x = _
      rw [StructureMap.cast_onSort, SignatureNames.restrictStructureMap_apply]
      simp only [cast_eq, NaturalLinearPrimitiveChange.realModelHom_apply]
      rfl)

/-- Selected original maps retain their entire original rectangular state
components, on every coefficient algebra and every retained sort. -/
theorem selectedOriginalHom_apply {A B : NaturalModels R P.theory} (f : A ⟶ B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (A.1 s.val) → K) :
    (selectedOriginalHom U f).val.app K s x = f.val.app K s.val x := rfl

/-- Actual declaration selection acts on the original independent category,
including Homs and Isos between different sigma-rank families. -/
def originalSelectionFunctor : NaturalModels R P.theory ⥤ NaturalModels R (Selected.theory U) where
  obj := selectedOriginalModel U
  map := selectedOriginalHom U
  map_id A := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl
  map_comp f g := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    rfl

/-- Fixed-side selection is generated from the same original a_R. The
caller supplies only the permitted raw fixed declaration context. -/
def selectedFixedOriginal
    (a : ModelGroupoid (TotalCategory (PolynomialTotalTerminals.polynomialTotalSemantics R)))
    (fixedContext : DeclarationContext (requiredPresentation a.of.base.obj)) :
    NaturalModels R (Selected.theory fixedContext) :=
  (originalSelectionFunctor fixedContext).obj (namedFixed a)

end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory PolynomialSupportedTerminals

variable {P Q : PrimitivePresentation.{u}}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {R : Type u} [CommRing R]

/-- The identity state family from an original pulled model to its original
codomain is preserving by the owning whole-model evaluation readout. -/
private def originalPullbackChange (I : Interpretation P.theory Q.theory)
    (B : NaturalModels R Q.theory) :
    NaturalLinearPrimitiveChange I (B.2.interpretationPullback I) B.2 :=
  ⟨(fun s => (identityLinearStateFamily R (B.1 ∘ I.onSort)) s), fun K _ _ => by
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨eqToHom (B.2.interpretationPullback_evaluate I K), ?_⟩
    intro s x
    simp only [Model.eqToHom_apply, cast_eq]
    rfl⟩

/-- The original supported interpretation commutes with actual declaration
selection on the whole independent natural category. The selected target
and every map are derived from the original trees, not supplied as a square. -/
theorem originalSelection_pullback
    {U : DeclarationContext P} {V : DeclarationContext Q}
    {I : Interpretation P.theory Q.theory} (support : RepresentativeSupported I U V) :
    interpretationPullbackFunctor (R := R) I ⋙ originalSelectionFunctor U =
      originalSelectionFunctor V ⋙ interpretationPullbackFunctor support.restrictedInterpretation := by
  have objects (B : NaturalModels R Q.theory) :
      (originalSelectionFunctor U).obj ((interpretationPullbackFunctor I).obj B) =
        (interpretationPullbackFunctor support.restrictedInterpretation).obj
          ((originalSelectionFunctor V).obj B) := by
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    apply NaturalStructure.eq_of_toStructure_eq
    intro K inst alg
    let changed := ambientSelectedChange support (originalPullbackChange I B)
    let selectedB := ambientModelSelect B.2 V
    let phi : (ambientModelSelect (B.2.interpretationPullback I) U).evaluate K ⟶
        (selectedB.interpretationPullback support.restrictedInterpretation).evaluate K :=
      changed.toModelHom K ≫
        eqToHom (selectedB.interpretationPullback_evaluate support.restrictedInterpretation K).symm
    have raw (s : Selected.SortName U)
        (x : Fin (B.1 (I.onSort s.val)) → K) : phi.hom.onSort s x = x := by
      simp only [phi, Model.comp_apply, Model.eqToHom_apply, cast_eq,
        NaturalLinearPrimitiveChange.toModelHom_apply]
      change (ambientSelectedChange support (originalPullbackChange I B)).val.app K s x = x
      rw [ambientSelectedChange_apply]
      rfl
    have assignments {Gamma : List (Selected.SortName U)}
        (xs : Assignment (fun s : Selected.SortName U => Fin (B.1 (I.onSort s.val)) → K) Gamma) :
        xs.map phi.hom.onSort = xs := by
      apply Assignment.ext
      intro s v
      exact raw s (xs v)
    refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
    · funext op xs
      have comm := phi.hom.total_comm op xs
      rw [raw, assignments] at comm
      exact comm
    · funext r
      exact isEmptyElim r
    · funext p
      exact isEmptyElim p
    · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
    · funext q xs
      have comm := phi.hom.quantity_comm q xs
      rw [raw, assignments] at comm
      exact comm
  refine CategoryTheory.Functor.ext objects ?_
  intro A B f
  apply NaturalModels.hom_ext
  intro K inst alg s x
  simp only [Functor.comp_map, NaturalModels.comp_apply, NaturalModels.eqToHom_apply,
    cast_eq, interpretationPullbackFunctor_map_apply, selectedOriginalHom_apply]
  rfl

/-- Restrict the same whole original identification, preserving its inverse
and all original ranks. Only its raw representative and tree support enter. -/
def selectOriginalIdentification
    {U : DeclarationContext P} {V : DeclarationContext Q}
    {I : Interpretation P.theory Q.theory} (support : RepresentativeSupported I U V)
    (A : NaturalModels R P.theory) (a : NaturalModels R Q.theory)
    (alpha : A ≅ (interpretationPullbackFunctor I).obj a) :
    (originalSelectionFunctor U).obj A ≅
      (interpretationPullbackFunctor support.restrictedInterpretation).obj
        ((originalSelectionFunctor V).obj a) :=
  (originalSelectionFunctor U).mapIso alpha ≪≫
    eqToIso (Functor.congr_obj (originalSelection_pullback support) a)

end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext

namespace SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals PolynomialTotalTerminals
attribute [local instance] requiredRelationEmpty requiredPartialEmpty

variable {R : Type u} [CommRing R]

/-- The bare original fixed a_R supplies its own named selected realization.
The raw supported representative acts on the same original identification,
including both Iso directions and arbitrary rectangular ranks. -/
def selectBareFixedIdentification
    {S : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
    (I : Interpretation S a.of.base.obj)
    (U : DeclarationContext (requiredPresentation S))
    (V : DeclarationContext (requiredPresentation a.of.base.obj))
    (support : RepresentativeSupported (namedInterpretation I) U V)
    (A : NaturalModels R S)
    (alpha : A ≅ (interpretationPullbackFunctor I).obj a.of.fiber) :
    (originalSelectionFunctor U).obj (namingFunctor.obj A) ≅
      (interpretationPullbackFunctor support.restrictedInterpretation).obj
        (selectedFixedOriginal a V) :=
  selectOriginalIdentification support (namingFunctor.obj A) (namedFixed a)
    (namedFixedIdentification I A a.of.fiber alpha)

section OriginalFiniteEndpoint
variable {k : Type u} [CommRing k] [Algebra k R]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
local instance originalFiniteRelation : IsEmpty (P.theory v).signature.Rel := P.relationEmpty v
local instance originalFinitePartial : IsEmpty (P.theory v).signature.Partial := P.partialEmpty v

/-- Every original external theory component is retained. Its raw quotient
reading only identifies the chosen original interpretation; no new target
model, completed native comparison or rank equality is required. -/
def finiteFixedIdentification
    (a : ModelGroupoid (TotalCategory (polynomialTotalSemantics R)))
    (tau : diagramPolynomialTheory P v ≅ a.of.base)
    (I : Interpretation (P.theory v) a.of.base.obj)
    (rep : (ObjectProperty.homMk (Theory.ofInterpretation I) :
      diagramPolynomialTheory P v ⟶ a.of.base) = tau.hom)
    (U : DeclarationContext (diagramPresentation P v))
    (V : DeclarationContext (requiredPresentation a.of.base.obj))
    (support : RepresentativeSupported (namedInterpretation I) U V)
    (D : SemanticDiagram P R)
    (alpha : (diagramTotalModel D v).fiber ≅
      (PolynomialTheory.modelPullback tau.hom).obj a.of.fiber) :
    (originalSelectionFunctor U).obj (namingFunctor.obj (diagramTotalModel D v).fiber) ≅
      (interpretationPullbackFunctor support.restrictedInterpretation).obj
        (selectedFixedOriginal a V) := by
  have read : PolynomialTheory.modelPullback (R := R) tau.hom =
      interpretationPullbackFunctor I := by
    rw [← rep]
    exact PolynomialTheory.modelPullback_representative I
  exact selectBareFixedIdentification a I U V support (diagramTotalModel D v).fiber
    (alpha ≪≫ eqToIso (Functor.congr_obj read a.of.fiber))

end OriginalFiniteEndpoint
end SHIGURE.ConstrainedChanges.FinitePolynomialFixedContext
