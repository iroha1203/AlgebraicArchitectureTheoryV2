import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedSyntax

/-! # Native supported polynomial diagram comparisons and terminals

The original supported syntax is imported from its prefix module. This module
retains the same native total-square proof, supported model/term consumers,
coefficient/context comparisons and rich whole-diagram terminals. The split
preserves every original declaration type and proof body.
-/

open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u wCtx
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

universe v w z

/-- A native square between two arrows over the same original theory arrow
is a total square after including both actual fiber comparisons. The proof
uses the existing unit and compositor coherence, rather than replacing κ. -/
theorem totalSquare_of_nativeSquare {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {X Y : J}
    {A₀ B₀ : F.obj ⟨Opposite.op X⟩} {A₁ B₁ : F.obj ⟨Opposite.op Y⟩}
    (u : X ⟶ Y)
    (h : A₀ ⟶ (F.map u.op.toLoc).toFunctor.obj A₁)
    (h' : B₀ ⟶ (F.map u.op.toLoc).toFunctor.obj B₁)
    (a : A₀ ⟶ B₀) (b : A₁ ⟶ B₁)
    (square : a ≫ h' =
      h ≫ (F.map u.op.toLoc).toFunctor.map b) :
    (Pseudofunctor.CoGrothendieck.ι F X).map a ≫
      (⟨u, h'⟩ : (⟨X, B₀⟩ : TotalCategory F) ⟶ ⟨Y, B₁⟩) =
        (⟨u, h⟩ : (⟨X, A₀⟩ : TotalCategory F) ⟶ ⟨Y, A₁⟩) ≫
          (Pseudofunctor.CoGrothendieck.ι F Y).map b := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
  simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.ι,
    F.mapComp_id_right_inv_app, F.mapComp_id_left_inv_app,
    CategoryTheory.Bicategory.Strict.rightUnitor_eqToIso,
    CategoryTheory.Bicategory.Strict.leftUnitor_eqToIso,
    PrelaxFunctor.map₂_eqToHom, ← CategoryTheory.Cat.Hom₂.comp_app,
    ← Functor.map_comp_assoc, ← NatTrans.naturality_assoc]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun f => f ≫ _) square

/-- A fully abstract native square supplies E22's complete comparison,
with the existing theory units on the two actual fiber isomorphisms.
The generic CoGrothendieck composition is proved before any concrete finite
diagram is substituted, so its original κ is retained without expansion. -/
private def nativeFiberComparison {J : Type u} [Category.{v} J]
    (F : TheorySemantics.{u,v,w,z} J) {X Y : J}
    {A₀ B₀ : F.obj ⟨Opposite.op X⟩} {A₁ B₁ : F.obj ⟨Opposite.op Y⟩}
    (u : X ⟶ Y)
    (h : A₀ ⟶ (F.map u.op.toLoc).toFunctor.obj A₁)
    (h' : B₀ ⟶ (F.map u.op.toLoc).toFunctor.obj B₁)
    (a : A₀ ≅ B₀) (b : A₁ ≅ B₁)
    (square : a.hom ≫ h' = h ≫ (F.map u.op.toLoc).toFunctor.map b.hom) :
    TotalComparison F
      (show (⟨X, A₀⟩ : TotalCategory F) ⟶ ⟨Y, A₁⟩ from ⟨u, h⟩)
      (show (⟨X, B₀⟩ : TotalCategory F) ⟶ ⟨Y, B₁⟩ from ⟨u, h'⟩) := by
  let d : TotalComparisonData F ⟨X, A₀⟩ ⟨Y, A₁⟩ ⟨X, B₀⟩ ⟨Y, B₁⟩ := {
    source := ⟨Iso.refl X, a ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨Opposite.op X⟩)).symm.app B₀⟩
    target := ⟨Iso.refl Y, b ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨Opposite.op Y⟩)).symm.app B₁⟩ }
  refine ⟨d, (d.square_iff _ _).2 ?_⟩
  change (Pseudofunctor.CoGrothendieck.ι F X).map a.hom ≫
      (⟨u, h'⟩ : (⟨X, B₀⟩ : TotalCategory F) ⟶ ⟨Y, B₁⟩) =
    (⟨u, h⟩ : (⟨X, A₀⟩ : TotalCategory F) ⟶ ⟨Y, A₁⟩) ≫
      (Pseudofunctor.CoGrothendieck.ι F Y).map b.hom
  exact totalSquare_of_nativeSquare F u h h' a.hom b.hom square

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialTotalTerminals

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} {D E : SemanticDiagram P R}

/-- The original simultaneous vertex family and its all-algebra generator
square supply E22's full actual comparison. Each incident edge consumes the
same original vertex isomorphism. The abstract native composition theorem
retains the existing theory units and κ before substituting this whole input. -/
def diagramTotalComparison (a : WholeDiagramComparison D E) (e : P.shape.Edge) :
    TotalComparison (polynomialTotalSemantics.{u} R) (diagramTotalChange D e) (diagramTotalChange E e) :=
  nativeFiberComparison (polynomialTotalSemantics.{u} R)
    (X := diagramPolynomialTheory P e.1) (Y := diagramPolynomialTheory P e.2.1)
    (A₀ := (diagramTotalModel D e.1).fiber) (B₀ := (diagramTotalModel E e.1).fiber)
    (A₁ := (diagramTotalModel D e.2.1).fiber) (B₁ := (diagramTotalModel E e.2.1).fiber)
    (show diagramPolynomialTheory P e.1 ⟶ diagramPolynomialTheory P e.2.1 from
      ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e)))
    (diagramTotalChange D e).fiber (diagramTotalChange E e).fiber
    (naturalModelCategoryIso.{u} (T := (diagramPolynomialTheory P e.1).obj) (a.vertexIso e.1))
    (naturalModelCategoryIso.{u} (T := (diagramPolynomialTheory P e.2.1).obj) (a.vertexIso e.2.1))
    (by
      apply NaturalModels.hom_ext (T := (diagramPolynomialTheory P e.1).obj)
      intro K inst alg s x
      change (E.edge e).val.app K s ((a.vertexIso e.1).hom.app K s x) =
        (a.vertexIso e.2.1).hom.app K ((P.interpretation e).onSort s)
          ((D.edge e).val.app K s x)
      exact a.square e K s x)

/-- The original whole-diagram comparison is consumed by E22's existing
full arrow-isomorphism equivalence, including its independent inverse states. -/
def diagramTotalArrowComparison (a : WholeDiagramComparison D E) (e : P.shape.Edge) :
    Arrow.mk (diagramTotalChange D e) ≅ Arrow.mk (diagramTotalChange E e) :=
  totalComparisonArrowIsoEquiv (polynomialTotalSemantics R) _ _ (diagramTotalComparison a e)

end SHIGURE.ConstrainedChanges.PolynomialTotalTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}

/-- Selection and the original interpreted state map commute on the entire
ordered input tuple, including repetitions and noninjective sort maps.
The proof consumes the original representative's positional selection API. -/
private theorem selectedMappedAssignment
    (support : RepresentativeSupported I U V)
    {X : P.signature.SortType → Type u} {Y : Q.signature.SortType → Type u}
    (m : ∀ s, X s → Y (I.onSort s))
    {Γ : List P.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations)
    (xs : Assignment X Γ) :
    cast (congrArg (Assignment (fun s : Selected.SortName V => Y s.val)) (support.context_map Γ kept))
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort) =
      Selected.selectAssignment (X := Y) (Y := fun s : Selected.SortName V => Y s.val)
        (fun s _ => Equiv.refl (Y s)) (support.mapSortsSupported kept)
        ((xs.map m).mapSorts I.onSort) := by
  apply Assignment.ext
  intro t index
  obtain ⟨j, rfl⟩ : ∃ j : Var (Γ.map I.onSort) t.val,
      Selected.selectVar (support.mapSortsSupported kept) j = index :=
    ⟨Selected.ambientVar (support.mapSortsSupported kept) index,
      Selected.selectVar_ambientVar _ index⟩
  refine Var.forall_mapSorts I.onSort (P := fun {s} j =>
    (cast (congrArg (Assignment (fun s : Selected.SortName V => Y s.val)) (support.context_map Γ kept))
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) kept xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort))
      (Selected.selectVar (support.mapSortsSupported kept) j) =
    (Selected.selectAssignment (X := Y) (Y := fun s : Selected.SortName V => Y s.val)
        (fun s _ => Equiv.refl (Y s)) (support.mapSortsSupported kept)
      ((xs.map m).mapSorts I.onSort)) (Selected.selectVar (support.mapSortsSupported kept) j)) ?_ j
  intro s i
  rw [Assignment.cast_context_apply (support.context_map Γ kept)]
  have position := support.mapSorts_selectVar kept i
  have inverse := congrArg (cast (congrArg
    (fun ctx => Var ctx (support.onSort ⟨s, varKept kept i⟩)) (support.context_map Γ kept).symm)) position
  have inversePosition :
      cast (congrArg (fun ctx => Var ctx (support.onSort ⟨s, varKept kept i⟩))
        (support.context_map Γ kept).symm)
          (Selected.selectVar (support.mapSortsSupported kept) (i.mapSorts I.onSort)) =
      (Selected.selectVar kept i).mapSorts support.onSort := by
    simpa only [cast_cast, cast_eq] using inverse.symm
  rw [inversePosition, Assignment.mapSorts_apply, Assignment.map_apply,
    Selected.selectAssignment_selectVar, Selected.selectAssignment_selectVar,
    Assignment.mapSorts_apply, Assignment.map_apply]
  rfl

/-- Retyping both a term and its input tuple along the same context equality
preserves its original evaluation judgment. -/
private theorem termCastEvaluates {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    {s : sig.SortType} (same : Γ = Δ) (t : Term sig Γ s) (A : Structure sig)
    (xs : Assignment A.carrier Γ) (y : A.carrier s) :
    (t.castContext same).Evaluates A (cast (congrArg (Assignment A.carrier) same) xs) y ↔
      t.Evaluates A xs y := by
  cases same
  rfl

variable [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]
  {R : Type u} [CommRing R]
  {m : P.signature.SortType → ℕ} {n : Q.signature.SortType → ℕ}

/-- Retain each independently supplied original linear map at the same
retained source sort. Original sort transport determines its target carrier. -/
def ambientSelectedLinearFamily (support : RepresentativeSupported I U V)
    (H : NaturalLinearStateFamily R I.onSort m n) :
    NaturalLinearStateFamily R support.restrictedInterpretation.onSort
      (m ∘ Subtype.val) (n ∘ Subtype.val) := fun s => H s.val

omit [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial] in
/-- Every actual native state-map value is the same original component;
this does not require invertibility, positive ranks or a nonzero ring. -/
theorem ambientSelectedLinearFamily_apply (support : RepresentativeSupported I U V)
    (H : NaturalLinearStateFamily R I.onSort m n)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m s.val) → K) :
    (ambientSelectedLinearFamily support H).app K s x = H.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]

/-- The actual retained total operation takes the same original value at
its original selected input tuple. This is read from native graph semantics. -/
private theorem ambientSelected_total (A : Structure P.signature)
    (f : P.signature.Total) (kept : Declaration.total f ∈ U.declarations)
    (xs : Assignment A.carrier (P.signature.totalArity f).inputs) :
    ((Selected.names U).restrict A).total ⟨f, kept⟩
      (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.total f)
        (Declaration.ofOperation_total_mem f kept) xs) = A.total f xs := by
  have graph := ((selectedNames_matches (U := U) A).graph (.total f)
    (Declaration.ofOperation_total_mem f kept) xs (A.total f xs)).2
      ((A.graph_total_iff f xs _).2 rfl)
  simpa only [Selected.operation_total, Structure.graph_total_iff,
    Selected.selectResult_total, Equiv.refl_apply] using graph

/-- The original quantity value is retained with its own original input
arity and selected output, including nonlinear quantities. -/
private theorem ambientSelected_quantity (A : Structure P.signature)
    (q : P.signature.Quantity) (kept : Declaration.quantity q ∈ U.declarations)
    (xs : Assignment A.carrier (P.signature.quantityArity q).inputs) :
    ((Selected.names U).restrict A).quantity ⟨q, kept⟩
      (Selected.selectArgs (fun s _ => Equiv.refl (A.carrier s)) (.quantity q)
        (Declaration.ofOperation_quantity_mem q kept) xs) = A.quantity q xs := by
  have graph := ((selectedNames_matches (U := U) A).graph (.quantity q)
    (Declaration.ofOperation_quantity_mem q kept) xs (A.quantity q xs)).2
      ((A.graph_quantity_iff q xs _).2 rfl)
  have result : Selected.selectResult (U := U) (X := A.carrier)
      (Y := fun s : Selected.SortName U => A.carrier s.val) (fun s _ => Equiv.refl (A.carrier s))
      (.quantity q) (Declaration.ofOperation_quantity_mem q kept) (A.quantity q xs) =
        A.quantity q xs := rfl
  simpa only [Selected.operation_quantity, Structure.graph_quantity_iff, result] using graph

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- Every originally preserving primitive evaluation selects to the actual
retained replacement program. The original tuple map is transported by the
same original variable-position square used by representative selection. -/
private theorem ambientSelected_operation_evaluates
    (support : RepresentativeSupported I U V)
    {X : P.signature.SortType → Type u} (B : Structure Q.signature)
    (m : ∀ s, X s → B.carrier (I.onSort s))
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (xs : Assignment X op.arity.inputs) (y : X op.arity.output)
    (original : (I.translation.operation op).Evaluates B ((xs.map m).mapSorts I.onSort) (m _ y)) :
    (support.operation op kept).Evaluates ((Selected.names V).restrict B)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (X s)) (operationInputs op kept) xs).map
        (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort) (m _ y) := by
  have selected := (ambientSelectedTerm_evaluates_iff (U := V) B (I.translation.operation op)
    (support.mapSortsSupported (operationInputs op kept))
    (support.sorts op.arity.output (operationOutput op kept))
    (support.operationReferences op kept) (support.operations op kept)
    ((xs.map m).mapSorts I.onSort) (m _ y)).2 original
  rw [← support.operation_recover op kept,
    ← selectedMappedAssignment support m (operationInputs op kept) xs] at selected
  exact (termCastEvaluates (support.context_map op.arity.inputs (operationInputs op kept))
    (support.operation op kept) ((Selected.names V).restrict B) _ (m _ y)).1 selected

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges SemanticChanges.SetTheory

variable {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P} {V : DeclarationContext Q}
  {I : Interpretation P.theory Q.theory}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  [IsEmpty Q.signature.Rel] [IsEmpty Q.signature.Partial]

/-- The actual named native model retains all selected original required
Laws by the proved native graph comparison. This is an object of the existing
Model category, with no additional preservation or image certificate. -/
private def ambientNativeModel {P : PrimitivePresentation.{u}}
    [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
    (A : Model P.theory) (U : DeclarationContext P) : Model (Selected.theory U) :=
  ⟨(Selected.names U).restrict A.obj, fun l =>
    (selectedNames_law_iff (U := U) A.obj
      (P.theory.law ⟨l.val.val, l.property⟩)
        (Declaration.lawBody_subset_of_mem l.val.property)).2
          (A.property ⟨l.val.val, l.property⟩)⟩

/-- Original primitive preservation restricts to the actual selected native
models, on all raw carrier maps. No new target-preservation premise is used. -/
private theorem ambientNativePreserves
    (support : RepresentativeSupported I U V) (A : Model P.theory) (B : Model Q.theory)
    (m : CarrierMaps I A B) (original : PrimitivePreserves I A B m) :
    PrimitivePreserves support.restrictedInterpretation (ambientNativeModel A U) (ambientNativeModel B V)
      (fun s : Selected.SortName U => m s.val) where
  total f xs := by
    let kept := Declaration.ofOperation_total_mem f.val f.property
    obtain ⟨xs, rfl⟩ := (Selected.assignmentEquiv
      (fun s _ => Equiv.refl (A.obj.carrier s)) (operationInputs (.total f.val) kept)).surjective xs
    change (support.operation (.total f.val) kept).Evaluates ((Selected.names V).restrict B.obj)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (A.obj.carrier s))
        (operationInputs (.total f.val) kept) xs).map
          (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort)
      (m _ (((Selected.names U).restrict A.obj).total f
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.total f.val) kept xs)))
    have recover : ((Selected.names U).restrict A.obj).total f
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.total f.val) kept xs) =
          A.obj.total f.val xs := ambientSelected_total (U := U) A.obj f.val f.property xs
    rw [recover]
    exact ambientSelected_operation_evaluates support B.obj m (.total f.val) kept xs
      (A.obj.total f.val xs) (original.total f.val xs)
  quantity q xs := by
    let kept := Declaration.ofOperation_quantity_mem q.val q.property
    obtain ⟨xs, rfl⟩ := (Selected.assignmentEquiv
      (fun s _ => Equiv.refl (A.obj.carrier s)) (operationInputs (.quantity q.val) kept)).surjective xs
    change (support.operation (.quantity q.val) kept).Evaluates ((Selected.names V).restrict B.obj)
      (((Selected.selectAssignment (fun s _ => Equiv.refl (A.obj.carrier s))
        (operationInputs (.quantity q.val) kept) xs).map
          (fun s : Selected.SortName U => m s.val)).mapSorts support.onSort)
      (m _ (((Selected.names U).restrict A.obj).quantity q
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.quantity q.val) kept xs)))
    have recover : ((Selected.names U).restrict A.obj).quantity q
        (Selected.selectArgs (fun s _ => Equiv.refl (A.obj.carrier s)) (.quantity q.val) kept xs) =
          A.obj.quantity q.val xs := ambientSelected_quantity (U := U) A.obj q.val q.property xs
    rw [recover]
    exact ambientSelected_operation_evaluates support B.obj m (.quantity q.val) kept xs
      (A.obj.quantity q.val xs) (original.quantity q.val xs)
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

variable {R : Type u} [CommRing R]
  {m : P.signature.SortType → ℕ} {n : Q.signature.SortType → ℕ}

/-- The original all-algebra natural reduct evaluates to its actual named
native model, including every selected original Law. -/
theorem ambientModelSelect_evaluate_native
    (A : NaturalModel R P.theory m) (U : DeclarationContext P)
    (K : Type u) [CommRing K] [Algebra R K] :
    (ambientModelSelect A U).evaluate K = ambientNativeModel (A.evaluate K) U := by
  apply ObjectProperty.FullSubcategory.ext
  exact A.val.toStructure_restrict (Selected.names U) K

/-- Every original independent natural S-linear preserving change restricts
to the original proper context, before any polynomial coefficient image is
chosen. Native primitive preservation and its exact map readback are derived
from the original equations over every coefficient algebra. -/
def ambientSelectedChange (support : RepresentativeSupported I U V)
    {A : NaturalModel R P.theory m} {B : NaturalModel R Q.theory n}
    (H : NaturalLinearPrimitiveChange I A B) :
    NaturalLinearPrimitiveChange support.restrictedInterpretation
      (ambientModelSelect A U) (ambientModelSelect B V) :=
  ⟨ambientSelectedLinearFamily support H.val, fun K _ _ => by
    have native := ambientNativePreserves support (A.evaluate K) (B.evaluate K)
      (H.val.app K) (H.property K)
    let f := eqToHom (ambientModelSelect_evaluate_native A U K) ≫ native.toModelHom ≫
      support.restrictedInterpretation.pullback.map
        (eqToHom (ambientModelSelect_evaluate_native B V K).symm)
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨f, ?_⟩
    intro s x
    simp only [f, Model.comp_apply, Model.eqToHom_apply, Interpretation.pullback_map_apply,
      PrimitivePreserves.toModelHom_apply]
    rfl⟩

/-- All original rectangular state matrices and all map values survive on
the retained sorts, including noninvertible changes and zero ranks. -/
theorem ambientSelectedChange_apply (support : RepresentativeSupported I U V)
    {A : NaturalModel R P.theory m} {B : NaturalModel R Q.theory n}
    (H : NaturalLinearPrimitiveChange I A B)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName U)
    (x : Fin (m s.val) → K) :
    (ambientSelectedChange support H).val.app K s x = H.val.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- Retained sorts are original finite sorts, even when the selected context
is empty; no inhabited-sort premise is used. -/
instance selectedDiagramSortFinite (v : P.shape.Vertex) :
    Finite (Selected.signature (U v)).SortType :=
  Finite.of_injective
    (fun s : (Selected.signature (U v)).SortType => (show (P.signature v).SortType from s.val))
    (fun _ _ same => Subtype.ext same)

/-- Every selected required Law retains its original finite authored name. -/
instance selectedDiagramLawFinite (v : P.shape.Vertex) :
    Finite (Selected.theory (U v)).LawName :=
  Finite.of_injective
    (fun l : (Selected.theory (U v)).LawName => (show P.LawName v from l.val.val))
    (fun _ _ same => Subtype.ext (Subtype.ext same))

/-- Parameters remain independently indexed by their original name and
retained original carrier declaration. -/
abbrev selectedDiagramParameter :=
  {p : P.Parameter // Declaration.sort (P.parameterSort p) ∈ (U (P.parameterVertex p)).declarations}

/-- The parameter keeps its exact original sort and its original retention
witness, without introducing a new carrier or a chosen value. -/
def selectedDiagramParameterSort (p : selectedDiagramParameter P U) :
    (Selected.signature (U (P.parameterVertex p.val))).SortType :=
  ⟨P.parameterSort p.val, p.property⟩

/-- The whole retained coordinate type uses the existing finite primitive,
rectangular matrix and independent parameter coordinates of Definition 8.5. -/
abbrev selectedDiagramCoordinate :=
  PolynomialDiagramCoordinate P.shape (fun v => Selected.signature (U v))
    (fun v => P.rank v ∘ Subtype.val)
    (fun v => (P.degree v).restrict (Selected.names (U v)))
    (fun e => (diagramSelectedEquationEdge P U trees closed e).onSort)
    (selectedDiagramParameter P U) (fun p => P.parameterVertex p.val)
    (selectedDiagramParameterSort P U)

/-- Generic retained primitive coefficients are ordinary original X variables.
The assembled bounded record is built before imposing Laws or root equations;
a finished model is never a generator parameter. -/
def selectedDiagramGenericVertex (v : P.shape.Vertex) :
    CoefficientStructure (MvPolynomial (selectedDiagramCoordinate P U trees closed) k)
      (Selected.signature (U v)) (P.rank v ∘ Subtype.val) :=
  boundedCoefficientStructure ((P.degree v).restrict (Selected.names (U v)))
    (fun i => X (.inl ⟨v, i⟩))

/-- Read an original retained coordinate from the actual generic target
record. Original monomials are read after the established typed input rename;
no separate monomial bijection or truncated evaluation is assumed. -/
def selectedDiagramCoordinateRead : retainedDiagramCoordinates P U →
    MvPolynomial (selectedDiagramCoordinate P U trees closed) k
  | ⟨.inl ⟨v, .inl ⟨f, j, ν⟩⟩, kept⟩ =>
      coeff ν.val (MvPolynomial.rename
        (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, kept⟩)
        ((selectedDiagramGenericVertex P U trees closed v).total ⟨f, kept⟩ j))
  | ⟨.inl ⟨v, .inr ⟨q, j, ν⟩⟩, kept⟩ =>
      coeff ν.val (MvPolynomial.rename
        (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, kept⟩)
        ((selectedDiagramGenericVertex P U trees closed v).quantity ⟨q, kept⟩ j))
  | ⟨.inr (.inl ⟨e, s, i, j⟩), kept⟩ => X (.inr (.inl ⟨e, ⟨s, kept.1⟩, i, j⟩))
  | ⟨.inr (.inr ⟨p, j⟩), kept⟩ => X (.inr (.inr ⟨⟨p, kept⟩, j⟩))

/-- Every supported original extra or unit polynomial is substituted into
those same retained actual coordinates. All original output coefficients and
all monomials remain present in the source expression. -/
def selectedDiagramPolynomial (p : MvPolynomial P.Coordinate k)
    (support : (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    MvPolynomial (selectedDiagramCoordinate P U trees closed) k :=
  MvPolynomial.bind₁ (selectedDiagramCoordinateRead P U trees closed)
    (retainedPolynomial (retainedDiagramCoordinates P U) p support)

/-- The selected whole polynomial input retains the original finite shape,
all named path equations, every fixed block and inverse identification, all
supported extra and unit conditions, and every retained independent parameter.
Its path typing is proved from the original stored representatives and trees;
no completed target model or relation certificate is an input. -/
def supportedDiagramSpec
    (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
      (U (P.fixedVertex f)).declarations)
    (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
      (U (P.fixedVertex f)).declarations)
    (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
      (U (P.fixedVertex f)).declarations)
    (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
    (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    PolynomialDiagramSpec k where
  shape := P.shape
  signature v := Selected.signature (U v)
  sortFinite v := selectedDiagramSortFinite P U v
  totalFinite v := selectedDiagramTotalFinite P v (U v)
  quantityFinite v := selectedDiagramQuantityFinite P v (U v)
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName v := (Selected.theory (U v)).LawName
  lawFinite v := selectedDiagramLawFinite P U v
  equation v := selectedEquation (U v)
  rank v := P.rank v ∘ Subtype.val
  degree v := (P.degree v).restrict (Selected.names (U v))
  interpretation := diagramSelectedEquationEdge P U trees closed
  relationTyping := diagramSelectedEquationPath_relation P U trees closed
  sharedSorts e := {s | s.val ∈ P.sharedSorts e}
  sharedRanks e s kept := P.sharedRanks e s.val kept
  FixedBlock := P.FixedBlock
  fixedBlockFinite := inferInstance
  fixedVertex := P.fixedVertex
  fixedSignature := P.fixedSignature
  fixedNames f := retainedFixedSubsignature (U (P.fixedVertex f)) (P.fixedNames f)
    (fixedSorts f) (fixedTotals f) (fixedQuantities f)
  fixedRank := P.fixedRank
  fixedRanks f s := P.fixedRanks f s
  fixedData := P.fixedData
  InverseName := P.InverseName
  inverseFinite := inferInstance
  inverseMark := P.inverseMark
  Parameter := selectedDiagramParameter P U
  parameterFinite := inferInstance
  parameterVertex p := P.parameterVertex p.val
  parameterSort := selectedDiagramParameterSort P U
  EquationName := P.EquationName
  equationFinite := inferInstance
  UnitName := P.UnitName
  unitFinite := inferInstance
  extraEquation i := selectedDiagramPolynomial P U trees closed (P.extraEquation i) (extraSupport i)
  unitValue i := selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- Extract the actual whole retained coordinate array from every original
independent CAN0 object. Primitive coefficients come from its actual bounded
native reduct, rectangular matrices and parameter vectors from the same
original generator and parameter entries. No finished target candidate is input. -/
def selectedDiagramRawCoordinates (D : SemanticDiagram P R) :
    selectedDiagramCoordinate P U trees closed → R
  | .inl ⟨v, i⟩ => (boundedPrimitivePolynomialEquiv
      ((P.degree v).restrict (Selected.names (U v)))).symm
      ⟨(diagramContextModel D U v).val, diagramContextModel_bounded D U v⟩ i
  | .inr (.inl ⟨e, s, i, j⟩) => (D.edge e).val.matrices s.val i j
  | .inr (.inr ⟨p, j⟩) => D.parameters p.val j

/-- Reassembling all retained bounded entries recovers the exact original
named native reduct, including all operations and every output component. -/
theorem selectedDiagramRawCoordinates_vertex (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    (boundedPrimitivePolynomialEquiv ((P.degree v).restrict (Selected.names (U v)))
      (fun i => selectedDiagramRawCoordinates P U trees closed D (.inl ⟨v, i⟩))).val =
        (diagramContextModel D U v).val :=
  congrArg Subtype.val ((boundedPrimitivePolynomialEquiv
    ((P.degree v).restrict (Selected.names (U v)))).apply_symm_apply
      ⟨(diagramContextModel D U v).val, diagramContextModel_bounded D U v⟩)

/-- Evaluation of the actual generic target record is exactly coefficient
extraction of the same original native context reduct. The proof consumes
boundedCoefficientStructure_map and the already established whole readback. -/
theorem selectedDiagramGenericVertex_map (D : SemanticDiagram P R) (v : P.shape.Vertex) :
    (selectedDiagramGenericVertex P U trees closed v).map
      (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom =
        (diagramContextModel D U v).val.coefficients := by
  unfold selectedDiagramGenericVertex
  rw [← boundedCoefficientStructure_map]
  have values :
      (fun i => (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom
        (X (.inl ⟨v, i⟩) : MvPolynomial (selectedDiagramCoordinate P U trees closed) k)) =
      (fun i => selectedDiagramRawCoordinates P U trees closed D (.inl ⟨v, i⟩)) := by
    funext i
    exact MvPolynomial.aeval_X _ _
  rw [values]
  have recovered := congrArg NaturalStructure.coefficients
    (selectedDiagramRawCoordinates_vertex P U trees closed D v)
  rw [boundedPrimitivePolynomialEquiv_coefficients] at recovered
  exact recovered

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

omit [Algebra k R] in
/-- Renaming the actual retained total polynomial back to its original typed
input coordinates recovers the entire original polynomial and output entry. -/
theorem selectedTotal_rename_recover (v : P.shape.Vertex)
    (A : NaturalStructure R (P.signature v) (P.rank v))
    (f : (Selected.signature (U v)).Total)
    (j : Fin (P.rank v ((P.signature v).totalArity f.val).output)) :
    MvPolynomial.rename (totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f)
      ((A.restrict (Selected.names (U v))).coefficients.total f j) = A.coefficients.total f.val j := by
  rw [NaturalStructure.coefficients_restrict_total, MvPolynomial.rename_rename]
  have inverse : (⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f) ∘
      ⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f).symm) = id := by
    funext x
    exact Equiv.apply_symm_apply _ x
  change MvPolynomial.rename
      (⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f) ∘
        ⇑(totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) f).symm)
      (A.coefficients.total f.val j) = A.coefficients.total f.val j
  calc
    _ = MvPolynomial.rename id (A.coefficients.total f.val j) :=
      congrArg (fun e => MvPolynomial.rename e (A.coefficients.total f.val j)) inverse
    _ = _ := MvPolynomial.rename_id_apply _

omit [Algebra k R] in
/-- The same exact input-coordinate recovery applies to every retained
quantity polynomial, including nonlinear quantities and all output entries. -/
theorem selectedQuantity_rename_recover (v : P.shape.Vertex)
    (A : NaturalStructure R (P.signature v) (P.rank v))
    (q : (Selected.signature (U v)).Quantity)
    (j : Fin (P.rank v ((P.signature v).quantityArity q.val).output)) :
    MvPolynomial.rename (quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q)
      ((A.restrict (Selected.names (U v))).coefficients.quantity q j) = A.coefficients.quantity q.val j := by
  rw [NaturalStructure.coefficients_restrict_quantity, MvPolynomial.rename_rename]
  have inverse : (⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q) ∘
      ⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q).symm) = id := by
    funext x
    exact Equiv.apply_symm_apply _ x
  change MvPolynomial.rename
      (⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q) ∘
        ⇑(quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) q).symm)
      (A.coefficients.quantity q.val j) = A.coefficients.quantity q.val j
  calc
    _ = MvPolynomial.rename id (A.coefficients.quantity q.val j) :=
      congrArg (fun e => MvPolynomial.rename e (A.coefficients.quantity q.val j)) inverse
    _ = _ := MvPolynomial.rename_id_apply _

/-- Coefficient evaluation and input renaming commute before any concrete
record or whole-diagram fields are expanded. This is used for both primitive tags. -/
private theorem coefficientRename_evaluate {A B I J : Type u} [CommRing A] [CommRing B]
    (b : A →+* B) (e : I → J) (p : MvPolynomial I A) (ν : J →₀ ℕ) :
    b (coeff ν (MvPolynomial.rename e p)) = coeff ν (MvPolynomial.rename e (MvPolynomial.map b p)) := by
  calc
    _ = coeff ν (MvPolynomial.map b (MvPolynomial.rename e p)) := (MvPolynomial.coeff_map b _ ν).symm
    _ = _ := congrArg (coeff ν) (MvPolynomial.map_rename b e p)

/-- The actual generic target readback evaluates to each exact original
retained scalar, for every independently supplied original whole diagram.
This is the full vertex/matrix/parameter coordinate square before extra or
unit equations are tested. -/
theorem selectedDiagramCoordinateRead_aeval (D : SemanticDiagram P R)
    (c : retainedDiagramCoordinates P U) :
    MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramCoordinateRead P U trees closed c) = D.toNaturalDiagramData.coordinates c.val := by
  rcases c with ⟨c, kept⟩
  rcases c with ⟨v, i⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)
  · rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
    · let b : MvPolynomial (selectedDiagramCoordinate P U trees closed) k →+* R :=
        (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom
      let e := totalRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨f, kept⟩
      have evaluated := coefficientRename_evaluate b e
        ((selectedDiagramGenericVertex P U trees closed v).total ⟨f, kept⟩ j) ν.val
      have native := congrArg (fun C : CoefficientStructure R (Selected.signature (U v))
          (P.rank v ∘ Subtype.val) => C.total ⟨f, kept⟩ j)
        (selectedDiagramGenericVertex_map P U trees closed D v)
      have recovered := selectedTotal_rename_recover P U v (D.models v).val ⟨f, kept⟩ j
      change b (coeff ν.val (MvPolynomial.rename e
        ((selectedDiagramGenericVertex P U trees closed v).total ⟨f, kept⟩ j))) =
          coeff ν.val ((D.models v).val.coefficients.total f j)
      exact evaluated.trans ((congrArg
        (fun p => coeff ν.val (MvPolynomial.rename e p)) native).trans
          (congrArg (coeff ν.val) recovered))
    · let b : MvPolynomial (selectedDiagramCoordinate P U trees closed) k →+* R :=
        (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)).toRingHom
      let e := quantityRestrictionInputEquiv (Selected.names (U v)) (P.rank v) ⟨q, kept⟩
      have evaluated := coefficientRename_evaluate b e
        ((selectedDiagramGenericVertex P U trees closed v).quantity ⟨q, kept⟩ j) ν.val
      have native := congrArg (fun C : CoefficientStructure R (Selected.signature (U v))
          (P.rank v ∘ Subtype.val) => C.quantity ⟨q, kept⟩ j)
        (selectedDiagramGenericVertex_map P U trees closed D v)
      have recovered := selectedQuantity_rename_recover P U v (D.models v).val ⟨q, kept⟩ j
      change b (coeff ν.val (MvPolynomial.rename e
        ((selectedDiagramGenericVertex P U trees closed v).quantity ⟨q, kept⟩ j))) =
          coeff ν.val ((D.models v).val.coefficients.quantity q j)
      exact evaluated.trans ((congrArg
        (fun p => coeff ν.val (MvPolynomial.rename e p)) native).trans
          (congrArg (coeff ν.val) recovered))
  · have scalar := @MvPolynomial.aeval_X k R (selectedDiagramCoordinate P U trees closed)
      (inferInstance : CommSemiring k) (inferInstance : CommSemiring R)
      (inferInstance : Algebra k R) (selectedDiagramRawCoordinates P U trees closed D)
      (show selectedDiagramCoordinate P U trees closed from .inr (.inl ⟨e, ⟨s, kept.1⟩, i, j⟩))
    exact scalar
  · have scalar := @MvPolynomial.aeval_X k R (selectedDiagramCoordinate P U trees closed)
      (inferInstance : CommSemiring k) (inferInstance : CommSemiring R)
      (inferInstance : Algebra k R) (selectedDiagramRawCoordinates P U trees closed D)
      (show selectedDiagramCoordinate P U trees closed from .inr (.inr ⟨⟨p, kept⟩, j⟩))
    exact scalar

/-- Every supported original polynomial has precisely the same value on the
actual whole target array. In particular this single evaluator identity
retains all original extra equations, unit tests and inverse-variable values. -/
theorem selectedDiagramPolynomial_aeval (D : SemanticDiagram P R)
    (p : MvPolynomial P.Coordinate k)
    (support : (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed p support) =
        MvPolynomial.aeval D.toNaturalDiagramData.coordinates p := by
  unfold selectedDiagramPolynomial
  rw [MvPolynomial.aeval_bind₁]
  have values := funext (selectedDiagramCoordinateRead_aeval P U trees closed D)
  rw [values, retainedPolynomial_aeval]

/-- The actual original whole diagram supplies the zero of every original
extra condition after the supported context action. -/
theorem selectedDiagram_extraEquation (D : SemanticDiagram P R) (i : P.EquationName)
    (support : (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed (P.extraEquation i) support) = 0 :=
  (selectedDiagramPolynomial_aeval P U trees closed D (P.extraEquation i) support).trans (D.equations i)

/-- The original unit remains a unit by the same full coordinate readback,
without assuming arbitrary coordinate polynomials invariant under GL changes. -/
theorem selectedDiagram_unitValue (D : SemanticDiagram P R) (i : P.UnitName)
    (support : (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    IsUnit (MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) support)) := by
  rw [selectedDiagramPolynomial_aeval]
  exact D.units i

/-- Context extraction retains the original inverse variable because its
actual unit scalar is identical. This does not identify inverse variables
after an arbitrary independent basis comparison. -/
theorem selectedDiagram_unitInverse (D : SemanticDiagram P R) (i : P.UnitName)
    (support : (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U) :
    D.toCandidate.unitInverse i * MvPolynomial.aeval (selectedDiagramRawCoordinates P U trees closed D)
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) support) = 1 := by
  rw [selectedDiagramPolynomial_aeval]
  exact D.toCandidate.unitEquation i

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- The actual original generator's arbitrary all-algebra preserving map
restricts through its original stored representative and is then retyped to
the selected literal polynomial equations, using the same original state family. -/
def diagramContextChange (D : SemanticDiagram P R) (e : P.shape.Edge) :=
  let support : RepresentativeSupported (diagramRepresentative e) (U e.1) (U e.2.1) :=
    closed.representative (Quiver.Hom.toPath e.2.2)
  selectedEquationChange (U e.1) (U e.2.1) (diagramSelectedEdge P U trees closed e)
    (ambientSelectedChange support
      (diagramAmbientChange D e))

/-- The complete retained natural map is the same original generator map,
including all rectangular entries, noninvertible maps and rank-zero carriers. -/
theorem diagramContextChange_apply (D : SemanticDiagram P R) (e : P.shape.Edge)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName (U e.1))
    (x : Fin (P.rank e.1 s.val) → K) :
    (diagramContextChange P U trees closed D e).val.app K s x = (D.edge e).val.app K s.val x := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R S : Type u} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))

/-- The complete raw finite-diagram context action commutes with every
original coefficient homomorphism, before Law or root domains are imposed.
All retained primitive coefficients, every full rectangular matrix entry and
all independent parameter entries occur in this one whole-coordinate square. -/
theorem selectedDiagramRawCoordinates_baseChange (D : SemanticDiagram P R) (b : R →ₐ[k] S) :
    selectedDiagramRawCoordinates P U trees closed ((semanticDiagramCoefficientFunctor b).obj D) =
      fun c => b (selectedDiagramRawCoordinates P U trees closed D c) := by
  funext c
  rcases c with ⟨v, i⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩)
  · rcases i with ⟨f, j, ν⟩ | ⟨q, j, ν⟩
    · change coeff ν.val
        (((((semanticDiagramCoefficientFunctor b).obj D).models v).val.restrict
          (Selected.names (U v))).coefficients.total f j) =
        b (coeff ν.val (((D.models v).val.restrict (Selected.names (U v))).coefficients.total f j))
      rw [semanticDiagramCoefficientFunctor_models]
      change coeff ν.val ((((D.models v).val.baseChange b.toRingHom).restrict
        (Selected.names (U v))).coefficients.total f j) = _
      rw [← NaturalStructure.restrict_baseChange, NaturalStructure.coefficients_baseChange]
      exact MvPolynomial.coeff_map b.toRingHom _ ν.val
    · change coeff ν.val
        (((((semanticDiagramCoefficientFunctor b).obj D).models v).val.restrict
          (Selected.names (U v))).coefficients.quantity q j) =
        b (coeff ν.val (((D.models v).val.restrict (Selected.names (U v))).coefficients.quantity q j))
      rw [semanticDiagramCoefficientFunctor_models]
      change coeff ν.val ((((D.models v).val.baseChange b.toRingHom).restrict
        (Selected.names (U v))).coefficients.quantity q j) = _
      rw [← NaturalStructure.restrict_baseChange, NaturalStructure.coefficients_baseChange]
      exact MvPolynomial.coeff_map b.toRingHom _ ν.val
  · change ((((semanticDiagramCoefficientFunctor b).obj D).edge e).val.matrices s.val i j) = _
    rw [semanticDiagramCoefficientFunctor_edges, NaturalLinearStateFamily.matrices_semanticBaseChange]
    rfl
  · exact semanticDiagramCoefficientFunctor_parameters b D p.val j

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport

/-- Every original independent whole object gives the actual retained
natural models and all preserving generator maps, with the original degree,
shared-sort and independent parameter data. This is existing NaturalDiagramData,
constructed before imposing its path, fixed or extra conditions. -/
def diagramContextNaturalData (D : SemanticDiagram P R) : NaturalDiagramData Qctx R where
  models v := selectedEquationModel (U v) (diagramContextModel D U v)
  bounds v := diagramContextModel_bounded D U v
  edge e := diagramContextChange P U trees closed D e
  shared e := by
    intro K inst alg s kept x j
    exact D.shared e K s.val kept x j
  parameters p := D.parameters p.val

/-- Generic extraction of the whole retained native diagram reads exactly
the same complete raw coordinate array already extracted from the original
object. No scalar or vertex coordinate is replaced by a finished model. -/
theorem diagramContextNaturalData_coordinates (D : SemanticDiagram P R) :
    (diagramContextNaturalData P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).coordinates =
      selectedDiagramRawCoordinates P U trees closed D := by
  funext c
  rcases c with ⟨v, i⟩ | (⟨e, s, i, j⟩ | ⟨p, j⟩) <;> rfl

/-- Each retained finite path keeps its exact original sort action after
forgetting only the retention witnesses. The original path may have any length. -/
theorem diagramContextPathSort {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (s : Selected.SortName (U a)) :
    (((Qctx).pathInterpretation p).onSort s).val = (P.pathInterpretation p).onSort s.val := by
  induction p with
  | nil => rfl
  | @cons b c p e ih =>
    change (P.interpretation ⟨b, c, e⟩).onSort (((Qctx).pathInterpretation p).onSort s).val =
      (P.interpretation ⟨b, c, e⟩).onSort ((P.pathInterpretation p).onSort s.val)
    exact congrArg (P.interpretation ⟨b, c, e⟩).onSort ih

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] {P : PolynomialDiagramSpec k}

/-- Original path-family evaluation at the empty path is the same full state. -/
private theorem naturalPathFamily_nil_app (D : NaturalDiagramData P R)
    (a : P.shape.Vertex) (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.signature a).SortType) (x : Fin (P.rank a s) → K) :
    (D.pathFamily (Quiver.Path.nil : Quiver.Path a a)).app K s x = x := rfl

/-- Original path-family evaluation appends the exact original generator
map at the original intermediate sort, without rechoosing a representative. -/
private theorem naturalPathFamily_cons_app (D : NaturalDiagramData P R)
    {a b c : P.shape.Vertex} (p : Quiver.Path a b) (e : b ⟶ c)
    (K : Type u) [CommRing K] [Algebra R K]
    (s : (P.signature a).SortType) (x : Fin (P.rank a s) → K) :
    (D.pathFamily (p.cons e)).app K s x =
      (D.edge ⟨b, c, e⟩).val.app K ((P.pathInterpretation p).onSort s) ((D.pathFamily p).app K s x) := rfl

/-- A dependent original state family commutes with its prescribed source
sort equality and the induced input/output rank casts. This proof is purely
typed transport and does not infer ranks from linear invertibility. -/
private theorem stateFamily_sortCast {σ τ : Type u} {f : σ → τ}
    {m : σ → ℕ} {n : τ → ℕ} (H : NaturalLinearStateFamily R f m n)
    {s t : σ} (same : s = t) (K : Type u) [CommRing K] [Algebra R K]
    (x : Fin (m s) → K) :
    cast (congrArg (fun z => Fin (n (f z)) → K) same) (H.app K s x) =
      H.app K t (cast (congrArg (fun z => Fin (m z) → K) same) x) := by
  cases same
  rfl

/-- Whole vector readbacks transfer a relation with its original rank
transport. Equality proofs are identified only after their actual source
and target ranks are fixed, so zero rings impose no new rank condition. -/
private theorem vectorRelation_of_castReadback {K : Type u}
    {n₀ n₁ m₀ m₁ : ℕ} (q₀ : n₀ = m₀) (q₁ : n₁ = m₁)
    (q : n₀ = n₁) (old : m₀ = m₁)
    (a : Fin n₀ → K) (b : Fin n₁ → K) (c : Fin m₀ → K) (d : Fin m₁ → K)
    (left : cast (congrArg (fun n => Fin n → K) q₀) a = c)
    (right : cast (congrArg (fun n => Fin n → K) q₁) b = d)
    (relation : ∀ j, c j = d (Fin.cast old j)) :
    ∀ j, a j = b (Fin.cast q j) := by
  cases q₀
  cases q₁
  cases left
  cases right
  exact relation

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.SetTheory SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ i, (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ i, (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (D : SemanticDiagram P R)

local notation "Qctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
local notation "Dctx" => diagramContextNaturalData P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D

/-- Every entire retained path state map is the exact original path map,
transported only by the original sort readback and its prescribed rank cast.
This includes arbitrary path lengths and the empty-path identity. -/
theorem diagramContextPathFamily_app {a b : P.shape.Vertex} (p : Quiver.Path a b)
    (K : Type u) [CommRing K] [Algebra R K] (s : Selected.SortName (U a))
    (x : Fin (P.rank a s.val) → K) :
    cast (congrArg (fun t => Fin (P.rank b t) → K)
      (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p s))
        (((Dctx).pathFamily p).app K s x) = (D.toNaturalDiagramData.pathFamily p).app K s.val x := by
  induction p with
  | nil =>
    rw [naturalPathFamily_nil_app, naturalPathFamily_nil_app]
    rfl
  | @cons b c p e ih =>
    rw [naturalPathFamily_cons_app, naturalPathFamily_cons_app]
    change cast (congrArg (fun t => Fin (P.rank c ((P.interpretation ⟨b, c, e⟩).onSort t)) → K)
      (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p s))
        ((D.edge ⟨b, c, e⟩).val.app K (((Qctx).pathInterpretation p).onSort s).val
          (((Dctx).pathFamily p).app K s x)) =
      (D.edge ⟨b, c, e⟩).val.app K ((P.pathInterpretation p).onSort s.val)
        ((D.toNaturalDiagramData.pathFamily p).app K s.val x)
    rw [stateFamily_sortCast (D.edge ⟨b, c, e⟩).val
      (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport p s) K _, ih]

/-- Every independent original whole diagram restricts to the actual finite
selected input. All original path relations, fixed reducts, extra equations
and unit tests are proved from the original data; no completed target object
or preservation certificate is supplied as an additional premise. -/
def diagramContextSemantic : SemanticDiagram Qctx R where
  toNaturalDiagramData := Dctx
  relations r K _ _ s x j := by
    exact vectorRelation_of_castReadback
      (congrArg (P.rank (P.shape.target r))
        (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          (P.shape.left r) s))
      (congrArg (P.rank (P.shape.target r))
        (diagramContextPathSort P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
          (P.shape.right r) s))
      (congrArg ((Qctx).rank (P.shape.target r)) (congrFun ((Qctx).relationTyping r).onSort_eq s))
      (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s.val))
      (((Dctx).pathFamily (P.shape.left r)).app K s x)
      (((Dctx).pathFamily (P.shape.right r)).app K s x)
      ((D.toNaturalDiagramData.pathFamily (P.shape.left r)).app K s.val x)
      ((D.toNaturalDiagramData.pathFamily (P.shape.right r)).app K s.val x)
      (diagramContextPathFamily_app P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        D (P.shape.left r) K s x)
      (diagramContextPathFamily_app P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport
        D (P.shape.right r) K s x)
      (D.relations r K s.val x) j
  fixed f K _ _ := by
    change (retainedFixedNames (U (P.fixedVertex f)) (P.fixedNames f).val
      (fixedSorts f) (fixedTotals f) (fixedQuantities f)).restrict
        (((D.models (P.fixedVertex f)).val.restrict (Selected.names (U (P.fixedVertex f)))).toStructure K) = _
    rw [NaturalStructure.toStructure_restrict, SignatureNames_restrict_comp]
    exact D.fixed f K
  equations i := by
    change MvPolynomial.aeval (Dctx).coordinates
      (selectedDiagramPolynomial P U trees closed (P.extraEquation i) (extraSupport i)) = 0
    rw [diagramContextNaturalData_coordinates]
    exact selectedDiagram_extraEquation P U trees closed D i (extraSupport i)
  units i := by
    change IsUnit (MvPolynomial.aeval (Dctx).coordinates
      (selectedDiagramPolynomial P U trees closed (P.unitValue i) (unitSupport i)))
    rw [diagramContextNaturalData_coordinates]
    exact selectedDiagram_unitValue P U trees closed D i (unitSupport i)

/-- The original extraction equivalence returns the complete context
candidate of every independently supplied whole semantic object. Its target
is generated from primitive arrays and scalar entries, not assumed as input. -/
def diagramContextCandidate : CandidateDiagram Qctx R :=
  (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).toCandidate

/-- Whole target evaluation recovers that same independently constructed
context semantic diagram, including its full root conditions and all paths. -/
theorem diagramContextCandidate_evaluate :
    (diagramContextCandidate P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).toSemantic =
      diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D :=
  (diagramContextSemantic P U trees closed fixedSorts fixedTotals fixedQuantities extraSupport unitSupport D).toCandidate_toSemantic

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals


namespace SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals SetTotalIsoExamples

/-- The existing Boolean theory has the original empty relation vocabulary. -/
instance booleanRelationEmpty : IsEmpty booleanTheory.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The existing Boolean theory has the original empty partial-operation vocabulary. -/
instance booleanPartialEmpty : IsEmpty booleanTheory.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

/-- The original two-sort quotient theory lies in the full polynomial
subcategory; its sort-swapping isomorphism is reused without a second theory. -/
def polynomialBooleanTheory : PolynomialTheory :=
  ⟨booleanTheory, inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩

/-- The original nonidentity sort swap is the same actual theory isomorphism
in the polynomial subcategory, with its previously proved quotient inverse. -/
def polynomialTheorySwap : polynomialBooleanTheory ≅ polynomialBooleanTheory :=
  ObjectProperty.isoMk _ theorySwap

/-- Independent rank-one natural carriers at both original sorts. There are
no primitive symbols in this existing theory; the state maps are still genuine
all-algebra linear families, rather than maps only on integer points. -/
def booleanNaturalModel (R : Type) [CommRing R] :
    NaturalModel R booleanTheory (fun _ => 1) :=
  ⟨{ total := fun f => nomatch f
     quantity := fun q => nomatch q }, fun _ _ _ l => nomatch l⟩

/-- The original independent natural model is an actual polynomial total object. -/
def booleanNaturalTotal (R : Type) [CommRing R] : TotalCategory (polynomialTotalSemantics R) :=
  ⟨polynomialBooleanTheory, ⟨fun _ => 1, booleanNaturalModel R⟩⟩

/-- Every original sort has the specified scalar linear map on every algebra,
retaining the original nonidentity sort map in its family type. -/
def scalarFamily {R : Type} [CommRing R] (i : Interpretation booleanTheory booleanTheory) (c : R) :
    NaturalLinearStateFamily R i.onSort (fun _ => 1) (fun _ => 1) :=
  fun _ => {
    app K _ _ := (algebraMap R K c) • (LinearMap.id :
      (ULift (Fin 1) → K) →ₗ[K] (ULift (Fin 1) → K))
    naturality f x j := by
      change f (algebraMap R _ c * x j) = algebraMap R _ c * f (x j)
      rw [map_mul, f.commutes] }

/-- Each scalar family preserves the original empty primitive vocabulary.
The input translation itself remains arbitrary, and may swap the two sorts. -/
def scalarChange {R : Type} [CommRing R] (i : Interpretation booleanTheory booleanTheory) (c : R) :
    NaturalLinearPrimitiveChange i (booleanNaturalModel R) (booleanNaturalModel R) :=
  ⟨scalarFamily i c, fun _ _ _ => {
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }⟩

/-- These actual mixed arrows retain their original scalar maps, interpreted
through the existing all-Hom correspondence of natural polynomial models. -/
def scalarTotalChange {R : Type} [CommRing R]
    (i : Interpretation booleanTheory booleanTheory) (c : R) :
    booleanNaturalTotal R ⟶ booleanNaturalTotal R :=
  ⟨ObjectProperty.homMk (Theory.ofInterpretation i),
    naturalChangeHomEquiv i (booleanNaturalModel R) (booleanNaturalModel R) (scalarChange i c)⟩

/-- A shared abstract two-step native equation is enough to compare the actual
polynomial total composites. Their common κ remains present and is cancelled
only after the native equation, avoiding concrete pseudofunctor expansion. -/
private theorem sameBase_square {J : Type u} [Category J]
    (F : TheorySemantics J) (T : J) (A : F.obj ⟨Opposite.op T⟩) (u v : T ⟶ T)
    (a h : A ⟶ (F.map u.op.toLoc).toFunctor.obj A)
    (b k : A ⟶ (F.map v.op.toLoc).toFunctor.obj A)
    (square : a ≫ (F.map u.op.toLoc).toFunctor.map k =
      h ≫ (F.map u.op.toLoc).toFunctor.map b) :
    let X : TotalCategory F := ⟨T, A⟩
    let mkU := fun f : A ⟶ (F.map u.op.toLoc).toFunctor.obj A =>
      (⟨u, f⟩ : X ⟶ X)
    let mkV := fun f : A ⟶ (F.map v.op.toLoc).toFunctor.obj A =>
      (⟨v, f⟩ : X ⟶ X)
    @CategoryStruct.comp (TotalCategory F) inferInstance X X X (mkU a) (mkV k) =
      @CategoryStruct.comp (TotalCategory F) inferInstance X X X (mkU h) (mkV b) := by
  let X : TotalCategory F := ⟨T, A⟩
  let mkU := fun f : A ⟶ (F.map u.op.toLoc).toFunctor.obj A =>
    (⟨u, f⟩ : X ⟶ X)
  let mkV := fun f : A ⟶ (F.map v.op.toLoc).toFunctor.obj A =>
    (⟨v, f⟩ : X ⟶ X)
  let compose := @CategoryStruct.comp (TotalCategory F) inferInstance X X X
  change compose (mkU a) (mkV k) = compose (mkU h) (mkV b)
  apply Pseudofunctor.CoGrothendieck.Hom.ext (compose (mkU a) (mkV k))
    (compose (mkU h) (mkV b)) rfl
  simp only [eqToHom_refl, Category.comp_id]
  change a ≫ ((F.map u.op.toLoc).toFunctor.map k ≫ _) =
    h ≫ ((F.map u.op.toLoc).toFunctor.map b ≫ _)
  rw [← Category.assoc, ← Category.assoc, square]

end SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

namespace SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals SetTotalIsoExamples

/-- Any original unit gives an actual native model isomorphism along the
nonidentity quotient sort swap. Both linear families are supplied explicitly. -/
def scalarSwapIso {R : Type} [CommRing R] (c : Rˣ) :
    (⟨fun _ => 1, booleanNaturalModel R⟩ : NaturalModels R booleanTheory) ≅
      ((polynomialTotalSemantics R).map polynomialTheorySwap.hom.op.toLoc).toFunctor.obj
        ⟨fun _ => 1, booleanNaturalModel R⟩ where
  hom := naturalChangeHomEquiv swapInterpretation (booleanNaturalModel R) (booleanNaturalModel R)
    (scalarChange swapInterpretation (c : R))
  inv := ⟨scalarFamily (Interpretation.identity booleanTheory) ((c⁻¹ : Rˣ) : R), fun _ _ _ => {
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }⟩
  hom_inv_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    funext j
    change algebraMap R K (↑(c⁻¹) : R) * (algebraMap R K (c : R) * x j) = x j
    rw [← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
  inv_hom_id := by
    apply NaturalModels.hom_ext
    intro K inst alg s x
    funext j
    change algebraMap R K (c : R) * (algebraMap R K (↑(c⁻¹) : R) * x j) = x j
    rw [← mul_assoc, ← map_mul, c.mul_inv, map_one, one_mul]

/-- Each endpoint has the original nonidentity theory isomorphism and its
independently specified native linear isomorphism. -/
def scalarEndpoint {R : Type} [CommRing R] (c : Rˣ) :
    TotalEndpointIso (polynomialTotalSemantics R) (booleanNaturalTotal R) (booleanNaturalTotal R) :=
  ⟨polynomialTheorySwap, scalarSwapIso c⟩

/-- The original scalar units give whole native-category isomorphisms
at identity theory as well, with explicitly constructed inverse families. -/
def scalarNativeIso {R : Type} [CommRing R] (c : Rˣ) :
    (⟨fun _ => 1, booleanNaturalModel R⟩ : NaturalModels R booleanTheory) ≅
      ⟨fun _ => 1, booleanNaturalModel R⟩ :=
  naturalModelCategoryIso {
    hom := scalarFamily (Interpretation.identity booleanTheory) (c : R)
    inv := scalarFamily (Interpretation.identity booleanTheory) (↑(c⁻¹) : R)
    hom_inv_id := by
      apply NaturalLinearStateFamily.ext
      intro K inst alg s x
      funext j
      change algebraMap R K (↑(c⁻¹) : R) * (algebraMap R K (c : R) * x j) = x j
      rw [← mul_assoc, ← map_mul, c.inv_mul, map_one, one_mul]
    inv_hom_id := by
      apply NaturalLinearStateFamily.ext
      intro K inst alg s x
      funext j
      change algebraMap R K (c : R) * (algebraMap R K (↑(c⁻¹) : R) * x j) = x j
      rw [← mul_assoc, ← map_mul, c.mul_inv, map_one, one_mul]
    total_comm _ _ _ f := nomatch f
    quantity_comm _ _ _ q := nomatch q }

/-- The target endpoint uses the actual native unit η of identity theory. -/
def scalarIdentityEndpoint {R : Type} [CommRing R] (c : Rˣ) :
    TotalEndpointIso (polynomialTotalSemantics R) (booleanNaturalTotal R) (booleanNaturalTotal R) where
  theoryIso := Iso.refl _
  stateIso := scalarNativeIso c ≪≫
    (polynomialCoefficientFamily.theoryUnit (CommRingCat.of R) polynomialBooleanTheory).app
      ⟨fun _ => 1, booleanNaturalModel R⟩

/-- Actual row composition reads the two original native carrier maps.
The category structure is the one stored in the owning polynomial row. -/
private theorem polynomialRow_comp_apply {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B C : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩}
    (f : A ⟶ B) (g : B ⟶ C)
    (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@CategoryStruct.comp ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B C f g).val.app K s x =
      g.val.app K s (f.val.app K s x) := rfl

/-- Equality transport in the actual stored row reads only its prescribed
original rank cast, independently of the model's natural operation fields. -/
private theorem polynomialRow_eqToHom_apply {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} (same : A = B)
    (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@eqToHom ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B same).val.app K s x =
      cast (congrArg (fun M : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩ =>
        Fin (M.1 s) → K) same) x := by
  cases same
  rfl

/-- The actual quotient sort-swap pullback reads the original state map
at the translated original sort, using the owning general pullback API. -/
private theorem swapPullback_apply {R : Type} [CommRing R]
    {A B : NaturalModels R booleanTheory} (f : A ⟶ B)
    (K : Type) [CommRing K] [Algebra R K] (s : Bool)
    (x : Fin (A.1 (Bool.not s)) → K) :
    (((polynomialTotalSemantics R).map polynomialTheorySwap.hom.op.toLoc).toFunctor.map f).val.app K s x =
      f.val.app K (Bool.not s) x := by
  change ((interpretationPullbackFunctor swapInterpretation).map f).val.app K s x = _
  exact interpretationPullbackFunctor_map_apply swapInterpretation f K s x

/-- The identity endpoint's original native unit η has the prescribed rank
cast and adds no scalar to the independently supplied original family. -/
private theorem scalarIdentityEndpoint_hom_apply {R : Type} [CommRing R] (c : Rˣ)
    (K : Type) [CommRing K] [Algebra R K] (s : Bool) (x : Fin 1 → K) :
    (scalarIdentityEndpoint c).stateIso.hom.val.app K s x =
      (scalarFamily (Interpretation.identity booleanTheory) (c : R)).app K s x := by
  simp only [scalarIdentityEndpoint, Iso.trans_hom, Iso.app_hom,
    polynomialCoefficientFamily_theoryUnit, eqToIso.hom, eqToHom_app,
    polynomialRow_comp_apply (R := R) polynomialBooleanTheory,
    polynomialRow_eqToHom_apply (R := R) polynomialBooleanTheory, cast_eq]
  rfl

/-- Equality of arrows in the actual stored polynomial row is detected
by all original carrier maps. Source and target arrows remain opaque variables. -/
private theorem polynomialRow_hom_ext {R : Type} [CommRing R] (T : PolynomialTheory.{0})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} {f g : A ⟶ B}
    (values : ∀ (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
      (x : Fin (A.1 s) → K), f.val.app K s x = g.val.app K s x) : f = g := by
  apply Subtype.ext
  exact NaturalLinearStateFamily.ext values

/-- Construct the original two-step total square from its all-algebra
native point equation. The coefficient ring, theory, models, quotient arrows
and native maps are variables while the full Hom and common κ proof is checked. -/
private theorem polynomialRow_twoStepSquare {R : Type} [CommRing R]
    (T : PolynomialTheory.{0}) (A : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
    (u v : T ⟶ T)
    (a h : A ⟶ ((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.obj A)
    (b k : A ⟶ ((polynomialTotalSemantics R).map v.op.toLoc).toFunctor.obj A)
    (points : ∀ (K : Type) [CommRing K] [Algebra R K] (s : T.obj.signature.SortType)
      (x : Fin (A.1 s) → K),
      (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map k).val.app K s (a.val.app K s x) =
        (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map b).val.app K s (h.val.app K s x)) :
    let X : TotalCategory (polynomialTotalSemantics R) := ⟨T, A⟩
    @CategoryStruct.comp (TotalCategory (polynomialTotalSemantics R)) inferInstance X X X
      (⟨u,a⟩ : X ⟶ X) (⟨v,k⟩ : X ⟶ X) =
    @CategoryStruct.comp (TotalCategory (polynomialTotalSemantics R)) inferInstance X X X
      (⟨u,h⟩ : X ⟶ X) (⟨v,b⟩ : X ⟶ X) := by
  apply sameBase_square (polynomialTotalSemantics R) T A u v a h b k
  apply polynomialRow_hom_ext T
  intro K inst alg s x
  exact (polynomialRow_comp_apply T a
    (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map k) K s x).trans
      ((points K s x).trans (polynomialRow_comp_apply T h
        (((polynomialTotalSemantics R).map u.op.toLoc).toFunctor.map b) K s x).symm)

/-- The same generic two-step result with the original four whole Hom
heads as its conclusion. Base equalities are eliminated while all arrows and
models are variables, so concrete applications never rebuild Hom records. -/
private theorem polynomialRow_wholeHomSquare {R : Type} [CommRing R]
    {X : TotalCategory (polynomialTotalSemantics R)} (a h b k : X ⟶ X)
    (sameSource : a.base = h.base) (sameTarget : k.base = b.base)
    (points : ∀ (K : Type) [CommRing K] [Algebra R K] (s : X.base.obj.signature.SortType)
      (x : Fin (X.fiber.1 s) → K),
      HEq ((((polynomialTotalSemantics R).map a.base.op.toLoc).toFunctor.map k.fiber).val.app K s
        (a.fiber.val.app K s x))
        ((((polynomialTotalSemantics R).map h.base.op.toLoc).toFunctor.map b.fiber).val.app K s
          (h.fiber.val.app K s x))) : a ≫ k = h ≫ b := by
  rcases X with ⟨T,A⟩
  rcases a with ⟨u,a⟩
  rcases h with ⟨u',h⟩
  rcases k with ⟨v,k⟩
  rcases b with ⟨v',b⟩
  change u = u' at sameSource
  change v = v' at sameTarget
  cases sameSource
  cases sameTarget
  apply polynomialRow_twoStepSquare T A u v a h b k
  intro K inst alg s x
  exact eq_of_heq (points K s x)

/-- The source negates and the target is identity, at their same original
rank-one endpoint carriers. The source theory comparison swaps the two original sorts. -/
def comparisons : TotalComparisonData (polynomialTotalSemantics ℤ)
    (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) (booleanNaturalTotal ℤ) :=
  ⟨scalarEndpoint (-1), scalarIdentityEndpoint 1⟩

/-- The first independently given translation has the original identity state map. -/
def positiveChange := scalarTotalChange swapInterpretation (1 : ℤ)

/-- The second independently given translated change negates every original state. -/
def negativeChange := scalarTotalChange (Interpretation.identity booleanTheory) (-1 : ℤ)

/-- Keeping the identity theory translation but the wrong positive scalar
supplies an independent failure of the state equation. -/
def wrongNegativeChange := scalarTotalChange (Interpretation.identity booleanTheory) (1 : ℤ)

/-- Nonidentity theory comparison is established in the original quotient,
independently of the state square and of a choice of polynomial coordinates. -/
theorem theory_comparison_nonidentity : comparisons.source.theoryIso.hom ≠ 𝟙 polynomialBooleanTheory := by
  intro same
  exact theorySwap_nonidentity (congrArg (fun f : polynomialBooleanTheory ⟶ polynomialBooleanTheory => f.hom) same)

/-- The raw mixed theory equation relates the original swap and identity translations. -/
theorem theory_square : comparisons.TheorySquare positiveChange negativeChange := rfl

/-- The original all-algebra scalar point equation is stated using the
original endpoint and change projections. These opaque typed heads keep
concrete state-map reconstruction out of the whole total-square proof. -/
private theorem mixed_original_point_square
    (K : Type) [CommRing K] [Algebra ℤ K] (s : Bool) (x : Fin 1 → K) :
    (((polynomialTotalSemantics ℤ).map positiveChange.base.op.toLoc).toFunctor.map
      negativeChange.fiber).val.app K s (comparisons.source.stateIso.hom.val.app K s x) =
    (((polynomialTotalSemantics ℤ).map positiveChange.base.op.toLoc).toFunctor.map
      comparisons.target.stateIso.hom).val.app K s (positiveChange.fiber.val.app K s x) := by
  have left := swapPullback_apply (R := ℤ)
    (A := (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory))
    (B := ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
      ⟨fun _ => 1, booleanNaturalModel ℤ⟩)
    negativeChange.fiber
    K s (comparisons.source.stateIso.hom.val.app K s x)
  have right := swapPullback_apply (R := ℤ)
    (A := (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory))
    (B := ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
      ⟨fun _ => 1, booleanNaturalModel ℤ⟩)
    comparisons.target.stateIso.hom K s
    (positiveChange.fiber.val.app K s x)
  have endpoint := scalarIdentityEndpoint_hom_apply (1 : ℤˣ) K (Bool.not s)
    (positiveChange.fiber.val.app K s x)
  have scalar :
      negativeChange.fiber.val.app K (Bool.not s)
          (comparisons.source.stateIso.hom.val.app K s x) =
      (scalarFamily (Interpretation.identity booleanTheory) (1 : ℤ)).app K (Bool.not s)
        (positiveChange.fiber.val.app K s x) := by
    funext j
    change algebraMap ℤ K (-1) * (algebraMap ℤ K (-1) * x j) =
      algebraMap ℤ K 1 * (algebraMap ℤ K 1 * x j)
    simp only [map_neg, map_one, neg_mul, one_mul, neg_neg]
  exact left.trans (scalar.trans (endpoint.symm.trans right.symm))

/-- The original all-algebra native scalar equation produces the mixed total
square by the opaque generic constructor. The original endpoints and arrows
are passed by their own projections, with the same original common κ. -/
private theorem native_total_square :
    comparisons.source.toHom ≫ negativeChange = positiveChange ≫ comparisons.target.toHom :=
  polynomialRow_wholeHomSquare comparisons.source.toHom positiveChange
    comparisons.target.toHom negativeChange rfl rfl
    (fun K _ _ s x => heq_of_eq (mixed_original_point_square K s x))

/-- The actual E22 state equation, with both κ maps and the literal theory
transport, follows for the independently supplied polynomial changes. -/
theorem state_square : comparisons.StateSquare positiveChange negativeChange theory_square := by
  obtain ⟨q, square⟩ := (comparisons.square_iff positiveChange negativeChange).2 native_total_square
  exact square

/-- The mixed original component equations are consumed by E22's full arrow
comparison equivalence; no alternate change category or semantic image is used. -/
def mixedArrowComparison : Arrow.mk positiveChange ≅ Arrow.mk negativeChange :=
  polynomialArrowComparison comparisons positiveChange negativeChange theory_square
    ((polynomialStateSquare_iff_forall comparisons positiveChange negativeChange theory_square).1 state_square)

/-- The original prescribed rank equality is independent of module isomorphism,
and is retained when extracting the full source GL from its mixed theory endpoint. -/
def mixedSourceMatrices : PolynomialBasisFamily ℤ (fun _ : Bool => 1) :=
  polynomialEndpointMatrices comparisons.source rfl

/-- The two independent natural changes really differ on an original integer
state. This rules out replacing the negative translated map by the positive one. -/
private theorem changes_distinct : wrongNegativeChange ≠ negativeChange := by
  intro same
  have state := Pseudofunctor.CoGrothendieck.Hom.congr same
  simp only [eqToHom_refl, Category.comp_id] at state
  have value := congrArg
    (fun f : (⟨fun _ => 1, booleanNaturalModel ℤ⟩ : NaturalModels ℤ booleanTheory) ⟶
      ((polynomialTotalSemantics ℤ).map (𝟙 polynomialBooleanTheory).op.toLoc).toFunctor.obj
        ⟨fun _ => 1, booleanNaturalModel ℤ⟩ => f.val.app ℤ false (fun _ => 1) (0 : Fin 1)) state
  change algebraMap ℤ ℤ 1 * 1 = algebraMap ℤ ℤ (-1) * 1 at value
  norm_num at value

/-- Two original squares with the same invertible source endpoint determine
one target change. Total-arrow conversion and iso cancellation are checked
with arbitrary family, objects and arrows before any concrete model is supplied. -/
private theorem totalComparison_rightEdge_eq {J : Type u} [Category J]
    (F : TheorySemantics J) {X₀ X₁ Y₀ Y₁ : TotalCategory F}
    (d : TotalComparisonData F X₀ X₁ Y₀ Y₁) (h : X₀ ⟶ X₁) (k l : Y₀ ⟶ Y₁)
    (left : d.Square h k) (right : d.Square h l) : k = l :=
  (cancel_epi d.source.toIso.hom).1
    (((d.square_iff h k).1 left).trans (((d.square_iff h l).1 right).symm))

/-- The same original endpoint data reject the wrong translated state map;
the independent state equation is essential when the theory equation holds. -/
theorem no_wrong_state_square : ¬ comparisons.Square positiveChange wrongNegativeChange := by
  intro square
  apply changes_distinct
  exact totalComparison_rightEdge_eq (polynomialTotalSemantics ℤ) comparisons positiveChange
    wrongNegativeChange negativeChange square ⟨theory_square, state_square⟩

/-- The independent mixed fixture supplies all original E22 component data,
including the nonidentity source sort swap and the distinct target theory. -/
def originalMixedComparison :
    TotalComparison (polynomialTotalSemantics ℤ) positiveChange negativeChange :=
  ⟨comparisons, theory_square, state_square⟩

/-- The original nonflat reduction is an actual coefficient arrow used by
the whole polynomial family, rather than a pointwise matrix replacement. -/
def mixedReduction : CommRingCat.of ℤ ⟶ CommRingCat.of (ZMod 2) :=
  CommRingCat.ofHom NaturalInterpretationDegreeExamples.reductionRingHom

/-- The same nonidentity mixed comparison survives a nonflat coefficient
change through the actual CoGrothendieck functor. Its original α and β states
are coefficient-changed and followed by the owning nonidentity-theory χ. -/
def reducedMixedComparison := polynomialComparison_baseChange mixedReduction originalMixedComparison

/-- Actual coefficient transport preserves the original mixed whole square.
Both sides use total composition, so the equality consumes the original κ/χ
compatibility through the owning functor's map_comp law. -/
theorem reduced_mixed_square :
    (polynomialTotalCoefficientFunctor mixedReduction).map comparisons.source.toHom ≫
      (polynomialTotalCoefficientFunctor mixedReduction).map negativeChange =
    (polynomialTotalCoefficientFunctor mixedReduction).map positiveChange ≫
      (polynomialTotalCoefficientFunctor mixedReduction).map comparisons.target.toHom := by
  rw [← Functor.map_comp, ← Functor.map_comp, native_total_square]

end SHIGURE.ConstrainedChanges.PolynomialMixedTerminalExamples
