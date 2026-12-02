import Formal.SHIGURE.Part3.SemanticChanges.OriginalPrimitiveReadout
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveInterpretations

/-!
# Comparison equations on the original graphs and sieves

Construction 7.5 tests a family of carrier maps directly against the
translated expressions on their source profiles. Setting 7.1 identifies
these computations with the primitives of the model pullback. This gives
the preserving-map condition in Theorem 7.6 for every carrier family.
-/

open CategoryTheory

universe u v w t t₁ k h d

namespace SHIGURE.SemanticChanges.PrimitiveStageData

open ActualPrimitivePredicate ProgramTerm

variable {S : Signature.{u}} {C : Cat.{v,w}} {O : Type t}
variable {r : StructureRule.{u,v,w,t,h,d} S C O} {X Y : S.SortType → C}
variable (v : PrimitiveStageData r Y)

/-- Test the written operation and quantity graphs at the mapped source input.
Relations and guards are tested at their own source monos, and partial values
are tested on that same source guard. -/
structure Equations (A : PrimitiveDiagram r X) (H : ∀ s, X s ⟶ Y s) : Prop where
  total (f : S.Total) : (v.total f).holds ((r.input (S.totalArity f).inputs).map H)
    (A.total f ≫ r.view.map (H _))
  relation (j : S.Rel) : v.relation j ((A.relation j).arrow ≫ (r.input (S.relInputs j)).map H)
  guard (p : S.Partial) : v.guard p ((A.domain p).arrow ≫ (r.input (S.partialArity p).inputs).map H)
  partialValue (p : S.Partial) : (v.partialOp p).holds
    ((A.domain p).arrow ≫ (r.input (S.partialArity p).inputs).map H)
    (A.partialValue p ≫ r.view.map (H _))
  quantity (q : S.Quantity) : (v.quantity q).holds ((r.input (S.quantityArity q).inputs).map H)
    (A.quantity q ≫ r.view.map (H _))

/-- A marked partial quantity has both forward guard preservation and the
value equation on precisely that guard. -/
theorem Equations.partialQuantity {v : PrimitiveStageData r Y} {A : PrimitiveDiagram r X}
    {H : ∀ s, X s ⟶ Y s} (e : v.Equations A H) (p : S.Partial) :
    v.guard p ((A.domain p).arrow ≫ (r.input (S.partialArity p).inputs).map H) ∧
      (v.partialOp p).holds ((A.domain p).arrow ≫ (r.input (S.partialArity p).inputs).map H)
        (A.partialValue p ≫ r.view.map (H _)) :=
  ⟨e.guard p, e.partialValue p⟩

/-- Observations use the prescribed component at their named fixed output.
Both endpoint models and every comparison component can be chosen before
choosing a diagram displaying the target computations. -/
def SixEquations (A : PrimitiveDiagram r X) (H : ∀ s, X s ⟶ Y s)
    {Name : Type*} (fixedSort : Name → S.SortType)
    (fixedValue : ∀ j, X (fixedSort j) ⟶ Y (fixedSort j)) : Prop :=
  v.Equations A H ∧
    ∀ (o : S.Total) (j : Name) (e : fixedSort j = (S.totalArity o).output),
      (v.total o).holds ((r.input (S.totalArity o).inputs).map H)
        (A.total o ≫ r.view.map (e ▸ fixedValue j))

/-- Restrict the known generic output to a generalized input and use functionality. -/
private theorem holds_iff_of_generic {D : Type*} [Category* D] {I V Z : D}
    (p : StageValue I V) {f : I ⟶ V} (hf : p.holds (𝟙 I) f) (x : Z ⟶ I) (y : Z ⟶ V) :
    p.holds x y ↔ y = x ≫ f := by
  have hx : p.holds x (x ≫ f) := by
    simpa only [Category.comp_id] using p.restrict hf x
  exact ⟨fun hy => p.functional hy hx, fun eq => eq.symm ▸ hx⟩

/-- The computed total graph at an arbitrary stage is evaluation of its
displayed primitive on the stage input. -/
theorem Computes.total_iff {v : PrimitiveStageData r Y} {B : PrimitiveDiagram r Y}
    (c : v.Computes B) (f : S.Total) {Z : r.Ambient} (x : Z ⟶ (r.input (S.totalArity f).inputs).obj Y)
    (y : Z ⟶ r.view.obj (Y (S.totalArity f).output)) :
    (v.total f).holds x y ↔ y = x ≫ B.total f :=
  holds_iff_of_generic _ (c.total f) x y

/-- The interpreted guard tests membership in the domain of a displayed
partial primitive when definedness agrees with the translated guard. -/
theorem Computes.guard_iff {v : PrimitiveStageData r Y} {B : PrimitiveDiagram r Y}
    (c : v.Computes B) (p : S.Partial) (same : v.guard p = (v.partialOp p).domain)
    {Z : r.Ambient} (x : Z ⟶ (r.input (S.partialArity p).inputs).obj Y) :
    v.guard p x ↔ Factors x (B.domain p) := by
  rw [same]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk, _⟩ := (c.partialOp p x y).mp hy
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k ≫ B.partialValue p, (c.partialOp p x _).mpr ⟨k, hk, rfl⟩⟩

/-- Any diagram computing the selected expressions gives precisely the
original stage equations. The partial graph identifies the value for
every lift through its displayed domain by monicity. -/
theorem equations_iff_evaluated (A : PrimitiveDiagram r X) (H : ∀ s, X s ⟶ Y s)
    {B : PrimitiveDiagram r Y} (c : v.Computes B)
    (guards : ∀ p, v.guard p = (v.partialOp p).domain) :
    v.Equations A H ↔ EvaluatedDiagramEquations r A B H := by
  constructor
  · intro e
    refine ⟨fun f => (c.total_iff f _ _).mp (e.total f),
      fun j => (c.relation j _).mp (e.relation j),
      fun p => (c.guard_iff p (guards p) _).mp (e.guard p), ?_,
      fun q => (holds_iff_of_generic _ (c.quantity q) _ _).mp (e.quantity q)⟩
    intro p k hk
    obtain ⟨j, hj, hv⟩ := (c.partialOp p _ _).mp (e.partialValue p)
    have eq : k = j := (cancel_mono (B.domain p).arrow).mp (hk.trans hj.symm)
    exact eq.symm ▸ hv
  · intro e
    exact ⟨fun f => (c.total_iff f _ _).mpr (e.total f),
      fun j => (c.relation j _).mpr (e.relation j),
      fun p => (c.guard_iff p (guards p) _).mpr (e.domain p),
      fun p => (c.partialOp p _ _).mpr (e.partialQuantity p),
      fun q => (holds_iff_of_generic _ (c.quantity q) _ _).mpr (e.quantity q)⟩

/-- In a family completed at its fixed names, the total graph equation at a
fixed output is exactly the corresponding written observation. -/
theorem sixEquations_iff_equations (A : PrimitiveDiagram r X) (H : ∀ s, X s ⟶ Y s)
    {Name : Type*} (fixedSort : Name → S.SortType)
    (fixedValue : ∀ j, X (fixedSort j) ⟶ Y (fixedSort j))
    (named : ∀ j, H (fixedSort j) = fixedValue j) :
    v.SixEquations A H fixedSort fixedValue ↔ v.Equations A H := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  intro o j e
  have fixed (s : S.SortType) (es : fixedSort j = s) :
      H s = (es ▸ fixedValue j) := by
    subst s
    exact named j
  simpa only [← fixed _ e] using h.total o

/-- On the actual model with its carrier identification, the original equations
recover each ordinary structure-preserving family. -/
theorem equations_iff_preserves {A B : O} (same : r.carrier B = Y)
    (H : ∀ s, r.carrier A s ⟶ Y s)
    (c : v.Computes (PrimitiveDiagram.reindex r same (primitiveAt r B)))
    (guards : ∀ p, v.guard p = (v.partialOp p).domain) :
    v.Equations (primitiveAt r A) H ↔
      r.Preserves (fun s => H s ≫ eqToHom (congrFun same s).symm) :=
  (v.equations_iff_evaluated _ H c guards).trans
    (CanonicalPrimitive.equations_iff_preserves same _ (PrimitiveDiagramAgreement.ofEq (r₀ := r) rfl) H)

/-- The six original equations characterize preservation for every family with
the prescribed fixed components. -/
theorem sixEquations_iff_preserves {A B : O} (same : r.carrier B = Y)
    (H : ∀ s, r.carrier A s ⟶ Y s) {Name : Type*} (fixedSort : Name → S.SortType)
    (fixedValue : ∀ j, r.carrier A (fixedSort j) ⟶ Y (fixedSort j))
    (named : ∀ j, H (fixedSort j) = fixedValue j)
    (c : v.Computes (PrimitiveDiagram.reindex r same (primitiveAt r B)))
    (guards : ∀ p, v.guard p = (v.partialOp p).domain) :
    v.SixEquations (primitiveAt r A) H fixedSort fixedValue ↔
      r.Preserves (fun s => H s ≫ eqToHom (congrFun same s).symm) :=
  (v.sixEquations_iff_equations _ H fixedSort fixedValue named).trans
    (v.equations_iff_preserves same H c guards)

end SHIGURE.SemanticChanges.PrimitiveStageData

namespace SHIGURE.SemanticChanges.CanonicalPrimitive.SharedPullback

open PrimitiveComparisonSquares

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t} {O₁ : Type t₁} {N : Type k}
variable {r₀ : StructureRule.{u,v,w,t,h,d} S C O₀} {r₁ : StructureRule.{u,v,w,t₁,h,d} T C O₁}
variable {sh : SharedSignature S T} {rk : StructureRule.{u,v,w,k,h,d} sh.signature C N}
variable {DL : SupportedInputComparison rk r₀ sh.left.onSort} {DR : SupportedInputComparison rk r₁ sh.right.onSort}
variable {L : NamedPrimitiveReduct.Realization r₀ rk sh.left DL} {R : NamedPrimitiveReduct.Realization r₁ rk sh.right DR}
variable {P : r₁.Category ⥤ r₀.Category} {σ : S.SortType → T.SortType}
variable {car : PullbackCarrierIdentification r₀ r₁ P σ} (D : SharedPullback L R car) {M : rk.Category}

/-- Read the fixed names of the shared reference in the stage equations. A diagram
presenting the same original computations gives the comparison presentation
already used by the full-Hom and groupoid equivalences. -/
theorem stageSixEquations_iff (target : ∀ B : O₁, PrimitiveDiagram r₀ (r₁.carrier B ∘ σ))
    (A : ReferencedPrimitiveModel L.reduct M) (B : ReferencedPrimitiveModel R.reduct M)
    (H : ∀ s : sh.VariableSort, r₀.carrier A.endpoint s.val ⟶ r₁.carrier B.endpoint (σ s.val))
    (v : PrimitiveStageData r₀ (r₁.carrier B.endpoint ∘ σ)) (c : v.Computes (target B.endpoint))
    (guards : ∀ p, v.guard p = (v.partialOp p).domain) :
    v.SixEquations (primitiveAt r₀ A.endpoint) (D.components A B H) sh.left.onSort (D.fixedValue A B) ↔
      D.SixEquations target A B H := by
  constructor
  · rintro ⟨h, obs⟩
    exact ⟨(v.equations_iff_evaluated _ _ c guards).mp h,
      fun o j e => (c.total_iff o _ _).mp (obs o j e)⟩
  · rintro ⟨h, obs⟩
    exact ⟨(v.equations_iff_evaluated _ _ c guards).mpr h,
      fun o j e => (c.total_iff o _ _).mpr (obs o j e)⟩

end SHIGURE.SemanticChanges.CanonicalPrimitive.SharedPullback
