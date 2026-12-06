import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionBase
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # Original vertex and edge data for fixed and total diagrams

Theorem 8.12's assembly step uses the existing model and Grothendieck
categories. No completed functor is a field of the original data.

Implementation notes: data and its identity/composition conditions are
separate. Fixed-theory edges are original primitive structure maps; total
edges retain separate theory and state maps, with the actual η/κ. These
are assembly interfaces; their concrete primitive realizations are supplied
separately, rather than treating an arbitrary semantic diagram as a raw model.
-/

universe j hj k hk u b hb w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory Opposite SemanticChanges

variable {J : Type j} [Category.{hj} J]

/-- Theorem 8.12 fixed-theory input: original lawful vertices and primitive maps.
The structure maps contain the original carrier functions and primitive equations. -/
structure PrimitiveFixedDiagramData (T : Theory.{u}) where
  /-- Each vertex is an independently supplied original Structure with all its Laws. -/
  vertex : J → Model T
  /-- Every original edge is specified before constructing any model-category arrow. -/
  edge : ∀ {i l : J}, (i ⟶ l) → StructureMap (vertex i).obj (vertex l).obj

namespace PrimitiveFixedDiagramData
variable {T : Theory.{u}} (D : PrimitiveFixedDiagramData (J := J) T)

/-- The raw identity and composite equations at every original sort and point. -/
structure Laws : Prop where
  /-- Identity edges keep the original carrier point. -/
  identity (i : J) (s : T.signature.SortType) (x : (D.vertex i).obj.carrier s) :
    (D.edge (𝟙 i)).onSort s x = x
  /-- Composite edges use the shared middle vertex, with no independently copied model. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m)
      (s : T.signature.SortType) (x : (D.vertex i).obj.carrier s) :
    (D.edge (f ≫ g)).onSort s x = (D.edge g).onSort s ((D.edge f).onSort s x)

/-- Generate the genuine model-valued functor from the original primitive equations. -/
def toFunctor (law : D.Laws) : J ⥤ Model T where
  obj := D.vertex
  map f := ObjectProperty.homMk (D.edge f)
  map_id i := Model.hom_ext (law.identity i)
  map_comp f g := Model.hom_ext (law.composition f g)

/-- The generated semantic edge retains every original carrier value. -/
theorem toFunctor_map_apply (law : D.Laws) {i l : J} (f : i ⟶ l)
    (s : T.signature.SortType) (x : (D.vertex i).obj.carrier s) :
    ((D.toFunctor law).map f).hom.onSort s x = (D.edge f).onSort s x := rfl

/-- Original vertex isomorphisms and the fixed-edge equations generate the entire fixed identification. -/
def fixedIdentification {K : Type k} [Category.{hk} K] (law : D.Laws)
    (ι : K ⥤ J) (fixed : K ⥤ Model T)
    (α : ∀ q, D.vertex (ι.obj q) ≅ fixed.obj q)
    (natural : ∀ {q r : K} (f : q ⟶ r),
      ObjectProperty.homMk (D.edge (ι.map f)) ≫ (α r).hom = (α q).hom ≫ fixed.map f) :
    ι ⋙ D.toFunctor law ≅ fixed :=
  NatIso.ofComponents α (fun f => natural f)

/-- The independent completion is constructed from all original vertices, edges and fixed isomorphisms. -/
def toCompletion {K : Type k} [Category.{hk} K] (law : D.Laws)
    (ι : K ⥤ J) (fixed : K ⥤ Model T)
    (α : ∀ q, D.vertex (ι.obj q) ≅ fixed.obj q)
    (natural : ∀ {q r : K} (f : q ⟶ r),
      ObjectProperty.homMk (D.edge (ι.map f)) ≫ (α r).hom = (α q).hom ≫ fixed.map f) :
    DiagramCompletion ι fixed :=
  diagramCompletionObj ι fixed (D.toFunctor law) (D.fixedIdentification law ι fixed α natural)

end PrimitiveFixedDiagramData

variable {B : Type b} [Category.{hb} B] (F : TheorySemantics.{b,hb,w,hw} B)

/-- Theorem 8.12 total input: independent theories, realizations and original base/state edge maps.
Implementation notes: the actual Grothendieck object and arrows are generated below;
no category structure, completed diagram, or comparison equivalence is an input field. -/
structure PrimitiveTotalDiagramData where
  /-- The theory chosen at each shared vertex. -/
  theory : J → B
  /-- The independently supplied actual realization of that vertex theory. -/
  model : ∀ i, F.obj (.mk (op (theory i)))
  /-- The original interpretation class of every edge. -/
  translation : ∀ {i l : J}, (i ⟶ l) → (theory i ⟶ theory l)
  /-- The whole original state map along that interpretation class. -/
  state : ∀ {i l : J} (f : i ⟶ l),
    model i ⟶ (F.map (translation f).op.toLoc).toFunctor.obj (model l)

namespace PrimitiveTotalDiagramData
variable {F} (D : PrimitiveTotalDiagramData (J := J) F)

/-- The original theory identity and composition equations, without any state certificate. -/
structure BaseLaws : Prop where
  /-- Theory identity edges are identities in the original theory category. -/
  identity (i : J) : D.translation (𝟙 i) = 𝟙 (D.theory i)
  /-- Theory composition is required on every pair of composable original edges. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    D.translation (f ≫ g) = D.translation f ≫ D.translation g

/-- The actual state identity and composition formulas, with η, κ and all dependent theory transports. -/
structure StateLaws (base : D.BaseLaws) : Prop where
  /-- The state identity includes the inverse pseudofunctor unitor. -/
  identity (i : J) :
    D.state (𝟙 i) = (F.mapId (.mk (op (D.theory i)))).inv.toNatTrans.app (D.model i) ≫
      eqToHom (congrArg (fun t : D.theory i ⟶ D.theory i =>
        (F.map t.op.toLoc).toFunctor.obj (D.model i)) (base.identity i).symm)
  /-- Composition includes the actual inverse compositor and the original base equality. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    D.state (f ≫ g) =
      (D.state f ≫ (F.map (D.translation f).op.toLoc).toFunctor.map (D.state g) ≫
        (F.mapComp (D.translation g).op.toLoc (D.translation f).op.toLoc).inv.toNatTrans.app (D.model m)) ≫
      eqToHom (congrArg (fun t : D.theory i ⟶ D.theory m =>
        (F.map t.op.toLoc).toFunctor.obj (D.model m)) (base.composition f g).symm)

/-- The actual vertex in mathlib's existing total category. -/
def vertex (i : J) : TotalCategory F := ⟨D.theory i, D.model i⟩

/-- The actual original edge, without imposing invertibility on its state. -/
def edge {i l : J} (f : i ⟶ l) : D.vertex i ⟶ D.vertex l :=
  ⟨D.translation f, D.state f⟩

/-- Generate the actual total diagram from the separate original theory and κ-state equations. -/
def toFunctor (base : D.BaseLaws) (state : D.StateLaws base) : J ⥤ TotalCategory F where
  obj := D.vertex
  map := D.edge
  map_id i := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (base.identity i)
    exact state.identity i
  map_comp f g := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (base.composition f g)
    exact state.composition f g

/-- Every original total edge retains its separately specified whole base component. -/
theorem toFunctor_map_base (base : D.BaseLaws) (state : D.StateLaws base)
    {i l : J} (f : i ⟶ l) : ((D.toFunctor base state).map f).base = D.translation f := rfl

/-- Every original total edge also retains the state component before any κ normalization. -/
theorem toFunctor_map_state (base : D.BaseLaws) (state : D.StateLaws base)
    {i l : J} (f : i ⟶ l) : totalState F ((D.toFunctor base state).map f) = D.state f := rfl

/-- All independent endpoint comparisons generate a natural isomorphism using the original κ-squares. -/
def comparison {E : PrimitiveTotalDiagramData (J := J) F}
    (baseD : D.BaseLaws) (stateD : D.StateLaws baseD)
    (baseE : E.BaseLaws) (stateE : E.StateLaws baseE)
    (β : ∀ i, TotalEndpointIso F (D.vertex i) (E.vertex i))
    (square : ∀ {i l : J} (f : i ⟶ l),
      (TotalComparisonData.mk (β i) (β l)).Square (D.edge f) (E.edge f)) :
    D.toFunctor baseD stateD ≅ E.toFunctor baseE stateE :=
  NatIso.ofComponents (fun i => (β i).toIso)
    (fun f => ((TotalComparisonData.mk (β _) (β _)).square_iff (D.edge f) (E.edge f)).1 (square f) |>.symm)

/-- Fixed theory comparisons γ and original state isomorphisms generate the full fixed identification. -/
def fixedIdentification {K : Type k} [Category.{hk} K]
    (base : D.BaseLaws) (state : D.StateLaws base) (ι : K ⥤ J)
    (fixed : K ⥤ TotalCategory F)
    (α : ∀ q, TotalEndpointIso F (D.vertex (ι.obj q)) (fixed.obj q))
    (square : ∀ {q r : K} (f : q ⟶ r),
      (TotalComparisonData.mk (α q) (α r)).Square (D.edge (ι.map f)) (fixed.map f)) :
    ι ⋙ D.toFunctor base state ≅ fixed :=
  NatIso.ofComponents (fun q => (α q).toIso)
    (fun f => ((TotalComparisonData.mk (α _) (α _)).square_iff (D.edge (ι.map f)) (fixed.map f)).1 (square f) |>.symm)

/-- Construct the independent total completion, retaining every original fixed theory and state identification. -/
def toCompletion {K : Type k} [Category.{hk} K]
    (base : D.BaseLaws) (state : D.StateLaws base) (ι : K ⥤ J)
    (fixed : K ⥤ TotalCategory F)
    (α : ∀ q, TotalEndpointIso F (D.vertex (ι.obj q)) (fixed.obj q))
    (square : ∀ {q r : K} (f : q ⟶ r),
      (TotalComparisonData.mk (α q) (α r)).Square (D.edge (ι.map f)) (fixed.map f)) :
    DiagramCompletion ι fixed :=
  diagramCompletionObj ι fixed (D.toFunctor base state) (D.fixedIdentification base state ι fixed α square)

end PrimitiveTotalDiagramData
end SHIGURE.ConstrainedChanges
