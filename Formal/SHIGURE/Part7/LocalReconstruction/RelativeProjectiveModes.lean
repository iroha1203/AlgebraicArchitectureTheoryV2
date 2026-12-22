import Formal.SHIGURE.Part7.LocalReconstruction.RelativeNamedModes
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeExactModes
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelCategory
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientCategory
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCategory

/-! # Projective polynomial models and equation subfunctors in Theorem 22.5

## Implementation notes

The projective module of an affine polynomial model represents its
sheaf up to a specified isomorphism. Keep the original sheaf table
next to this presentation when testing the names of changes. Use the
representing isomorphisms at both ends of every linear comparison. For
an equation subfunctor the quotient already keeps its own names. Test a
map of quotient sheaves by evaluating all its classes. Choosing lifts
to ambient polynomials could distinguish identical comparisons.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Modes

open AlgebraicGeometry CategoryTheory PolynomialRealizations

variable (R : Type u) [CommRing R]

section Projective

open ProjectiveTests.ModelTable

variable (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The two independent graph presentations over the spectrum of the ring,
with an actual identification on all projective tests. -/
def projective : ExactRow (LocallyFreePolynomialModels (Spec (.of R)) T) :=
  let N := SheafPolynomial.ModelTable.equivalence (Spec (.of R)) T
  ⟨Named.row N (equivalence R T),
    Named.recovery N (equivalence R T)
      (SheafPolynomial.ModelTable.reading_assembly (Spec (.of R)) T)⟩

variable {R T} {A B : LocallyFreePolynomialModels (Spec (.of R)) T}

/-- On the named presentation a test arrow represents a map precisely
when its carrier graphs give the transported linear family at every sort. -/
theorem projective_map_iff (f : A ⟶ B)
    (g : (reading R T).obj A ⟶ (reading R T).obj B) :
    ((projective R T).val.reading.functor.map f).snd = g ↔
      ∀ s, ((Presentation.choose A).recover.hom ≫ f ≫
        (Presentation.choose B).recover.inv).onSort s =
        Components.equiv _ _ g.maps s := by
  change (reading R T).map f = g ↔ _
  have inj : Function.Injective (fun h : (reading R T).obj A ⟶ (reading R T).obj B =>
      (assembly R T).map h) := fun _ _ => (fullyFaithful R T).map_injective
  rw [← inj.eq_iff, reading_map]
  exact ⟨fun h s => congrFun (congrArg LocallyFreePolynomialModels.Hom.onSort h) s,
    fun h => LocallyFreePolynomialModels.Hom.ext (funext h)⟩

/-- Rectangular comparisons have unique native maps with the recorded action
on the represented sheaves. The two ranks need not coincide. -/
theorem projective_arrow (g : (reading R T).obj A ⟶ (reading R T).obj B) :
    ∃! f : A ⟶ B, ∀ s, ((Presentation.choose A).recover.hom ≫ f ≫
      (Presentation.choose B).recover.inv).onSort s =
      Components.equiv _ _ g.maps s := by
  let K := (equivalence R T).fullyFaithfulFunctor
  refine ⟨K.preimage g, (projective_map_iff _ g).mp (K.map_preimage g), fun f h => ?_⟩
  exact K.map_injective (((projective_map_iff f g).mpr h).trans (K.map_preimage g).symm)

/-- The two given directions at a mark uniquely specify the original
isomorphism, including the choices of module presentations. -/
theorem projective_identification (g : (reading R T).obj A ≅ (reading R T).obj B) :
    ∃! f : A ≅ B, ∀ s,
      ((Presentation.choose A).recover.hom ≫ f.hom ≫
        (Presentation.choose B).recover.inv).onSort s =
          Components.equiv _ _ g.hom.maps s ∧
      ((Presentation.choose B).recover.hom ≫ f.inv ≫
        (Presentation.choose A).recover.inv).onSort s =
          Components.equiv _ _ g.inv.maps s := by
  let K := (equivalence R T).fullyFaithfulFunctor
  let f := K.preimageIso g
  have h := (projective_map_iff f.hom g.hom).mp (K.map_preimage g.hom)
  have q := (projective_map_iff f.inv g.inv).mp (K.map_preimage g.inv)
  exact ⟨f, fun s => ⟨h s, q s⟩,
    fun j hj => Iso.ext ((projective_arrow g.hom).unique (fun s => (hj s).1) h)⟩

end Projective

section Equations

open ProjectiveEquation

/-- The semantic category here uses the contravariant maps of algebra sheaves. -/
def projectiveEquations : ExactRow (ProjectiveEquation.Presentation R) :=
  ⟨Row.ofEquivalence (equivalence R), reading_assembly R⟩

variable {R} {P Q : ProjectiveEquation.Presentation R}

/-- The semantic substitution is computed on the coordinate quotient itself. -/
private theorem substitution (f : P ⟶ Q) :
    (reading R).map f = Graph.read ((P.native Q).symm f) :=
  (congrArg (reading R).map ((P.native Q).apply_symm_apply f).symm).trans (reading_native _)

/-- All positive and negative observations of a comparison are exactly
precomposition of evaluations by its coordinate map. -/
theorem projective_equation_iff (f : P ⟶ Q) (g : Graph P Q) :
    (reading R).map f = g ↔
      ∀ (A : CommAlgCat.{u} R) (x : P.Point A) (y : Q.Point A),
        g.table.graph A x y ↔ (P.ev x).comp ((P.native Q).symm f) = Q.ev y := by
  rw [substitution]
  let k := (P.native Q).symm f
  have h (A : CommAlgCat.{u} R) (x : P.Point A) (y : Q.Point A) :
      (Graph.read k).table.graph A x y ↔ (P.ev x).comp k = Q.ev y := by
    rw [Graph.graph_iff, ← (Q.pointEquiv A).injective.eq_iff]
    change Q.ev _ = Q.ev y ↔ _
    rw [Graph.ev_app, Graph.pull_read]
  refine ⟨fun e => e ▸ h, fun a => ?_⟩
  apply Graph.ext
  intro A x
  exact ((Graph.read k).graph_iff A x _).mp ((h A x _).mpr
    ((a A x _).mp ((g.graph_iff A x _).mpr rfl)))

/-- On every independently tested domain the observed graph recovers a
unique arrow of the actual sheaves, with no choice of polynomial representative. -/
theorem projective_equation_arrow (g : Graph P Q) :
    ∃! f : P ⟶ Q, ∀ (A : CommAlgCat.{u} R) (x : P.Point A) (y : Q.Point A),
      g.table.graph A x y ↔ (P.ev x).comp ((P.native Q).symm f) = Q.ev y := by
  have h : (reading R).map (P.native Q g.pull) = g :=
    (reading_native g.pull).trans g.read_pull
  refine ⟨_, (projective_equation_iff _ g).mp h, fun f hf => ?_⟩
  exact (equivalence R).functor.map_injective
    (((projective_equation_iff _ g).mpr hf).trans h.symm)

/-- At a specified identification the two generic solutions recover
both inverse substitutions. A single stalk or a single field is not used. -/
theorem projective_equation_mark (i : (reading R).obj P ≅ (reading R).obj Q) :
    ∃! f : P ≅ Q, (P.native Q).symm f.hom = Graph.pull i.hom ∧
      (Q.native P).symm f.inv = Graph.pull i.inv := by
  let K := (equivalence R).fullyFaithfulFunctor
  let f := K.preimageIso i
  have h {S T : ProjectiveEquation.Presentation R} (g : S ⟶ T)
      (t : Graph S T) (e : (reading R).map g = t) :
      (S.native T).symm g = t.pull :=
    (Graph.pull_read _).symm.trans (congrArg Graph.pull ((substitution g).symm.trans e))
  exact ⟨f, ⟨h f.hom _ (K.map_preimage i.hom), h f.inv _ (K.map_preimage i.inv)⟩,
    fun j hj => Iso.ext ((P.native Q).symm.injective
      (hj.1.trans (h f.hom _ (K.map_preimage i.hom)).symm))⟩

end Equations

end SHIGURE.Reconstruction.Relative.Modes
