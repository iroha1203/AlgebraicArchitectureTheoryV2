import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticFreeEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialMixedTerminalExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramIndexedExample

/-! # A conditional comparison between the two rank-one translations

## Implementation notes

For Construction 8.8 read the theory map of the source identification
after transport from the first translation index. This gives every value
the same source and target. Reading only the underlying diagram would
miss the difference between the two identifications of the positive edge.
The test uses the original quotient theory map, while the recovered arrow
in Corollary 8.9 retains the whole simultaneous comparison.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample.Endpoint

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialTotalTerminals PolynomialMixedTerminalExamples PolynomialIndexedMixedFixture
  PolynomialIndexedMixedNativeExample DiagramLaws

attribute [local instance] twoIndices original

local notation "edgeMap" => (ObjectProperty.ι (indexedModels (R := ℤ) (tests 2) originalIndex) ⋙
  FinitePolynomialConditional.edgeReadout (R := ℤ) spec shape (fun _ => rfl) originalIndex edge)
local notation "F" => (edgeMap ⋙ EndpointChoice.source.functor _)
local notation "fixed" => Functor.obj F (withTests true)
local notation "Fiber" => EndpointFiber F fixed
local notation "K" => (originalIndex.theory.toTheoryIndex.theory false)

/-- Transport from the first index uses the given walking isomorphism. -/
private def fromFirst : (i : Bool) → (false ⟶ i)
  | false => 𝟙 _
  | true => originalIndexArrow

/-- The source identification gives a comparable theory arrow at either index. -/
def value (x : Fiber) : (K).obj false ⟶ (K).obj true :=
  (K).map (fromFirst x.fst.obj.1) ≫ x.iso.hom.iso.hom.base

/-- The original triangle and the unique index arrow make this a discrete
evaluation on the full endpoint fiber of Construction 8.8. -/
def evaluation : Fiber ⥤ Discrete ((K).obj false ⟶ (K).obj true) where
  obj x := ⟨value x⟩
  map {x y} g := eqToHom (congrArg Discrete.mk (by
    have triangle : (g.fst.hom.vertexIso false).hom.base ≫ y.iso.hom.iso.hom.base =
        x.iso.hom.iso.hom.base :=
      congrArg (fun h : (F).obj x.fst ⟶ fixed => h.iso.hom.base)
        (endpointFiber_hom_condition F fixed g)
    have walk : fromFirst x.fst.obj.1 ≫ g.fst.hom.index = fromFirst y.fst.obj.1 :=
      InducedCategory.hom_ext (Subsingleton.elim _ _)
    unfold value
    rw [← triangle, g.fst.hom.vertex_base, ← Category.assoc, ← Functor.map_comp, walk]))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Accept the original nonidentity translation at the observed source. -/
def allowed : Set ((K).obj false ⟶ (K).obj true) := {(K).map originalIndexArrow}

/-- Use the positive edge with the prescribed swap and scalar minus one. -/
def positive : Fiber :=
  endpointFiberObj F fixed (withTests false) (asIso ((F).map mixed))

/-- The negative edge already has the prescribed source. -/
def negative : Fiber :=
  endpointFiberObj F fixed (withTests true) (Iso.refl _)

/-- The independent cross-index comparison satisfies the original triangle. -/
def comparison : positive ⟶ negative :=
  endpointFiberHom F fixed (x := positive) (y := negative) mixed (Category.comp_id _)

/-- Both objects pass the same nonempty singleton condition of (8.1). -/
theorem marked_good : Good evaluation allowed positive ∧ Good evaluation allowed negative := by
  have h : Good evaluation allowed negative := by
    apply Set.mem_singleton_iff.mpr
    exact Category.comp_id ((K).map originalIndexArrow)
  refine ⟨?_, h⟩
  change (evaluation.obj positive).as ∈ allowed
  rw [Discrete.eq_of_hom (evaluation.map comparison)]
  exact h

/-- Detect the nonidentity of the original theory map after transporting
both vertices to the Boolean theory in the mixed example. -/
private theorem swap_ne : (K).map originalIndexArrow ≠ 𝟙 ((K).obj false) := by
  intro h
  have bad : sourceVertexIso.hom.base = 𝟙 (diagramTotalModel (diagram false) false).base :=
    (mixedNativeComparison.vertex_base false).trans h
  let e := (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics ℤ)).mapIso
    (eqToIso (diagramVertex_readout false false))
  have read : e.inv ≫ sourceVertexIso.hom.base ≫ e.hom = comparisons.source.theoryIso.hom :=
    congrArg (fun i : booleanNaturalTotal ℤ ≅ booleanNaturalTotal ℤ => i.hom.base)
      sourceVertexIso_readout
  apply theory_comparison_nonidentity
  rw [← read, bad]
  exact (congrArg (fun t => e.inv ≫ t) (Category.id_comp e.hom)).trans e.inv_hom_id

/-- Replacing just the identification on the same positive edge by the
identity fails the very same condition of (8.1). -/
theorem identity_not_good :
    ¬ Good evaluation allowed (endpointFiberObj F fixed (withTests false) (Iso.refl _)) := by
  intro h
  have eq : (K).map (𝟙 false) ≫ 𝟙 ((K).obj false) = (K).map originalIndexArrow :=
    Set.mem_singleton_iff.mp h
  rw [Category.comp_id, CategoryTheory.Functor.map_id] at eq
  exact swap_ne eq.symm

end SHIGURE.ConstrainedChanges.DiagramLawExample.Endpoint
