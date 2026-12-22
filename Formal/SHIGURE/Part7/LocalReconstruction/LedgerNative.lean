import Formal.SHIGURE.Part7.LocalReconstruction.LedgerWhole
import Formal.SHIGURE.Part7.LocalReconstruction.LedgerGroupoid
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingFunctor

/-! # All split-ledger comparisons on the original groupoid

## Implementation notes

The induced category keeps the independent objects of Example 8.7 and
takes its homs from the full native diagrams of Part 3. The isomorphism
uses the original graph-reading operation on objects and the whole
comparison constructed from the same split-state graph on arrows.
Imposing a fixed basis is a separate restriction checked on the two
basis vectors. The unrestricted groupoid retains every state automorphism.
-/

universe u

namespace SHIGURE.Reconstruction.SplitLedger

open CategoryTheory Polynomial PolynomialRealizations ConstrainedChanges
  ConstrainedChanges.LedgerWholeComparisons ConstrainedChanges.PolynomialNaturalMaps
  SemanticChanges SemanticChanges.CompletionCandidates

noncomputable section

variable {R : Type u} [CommRing R]

/-- All original ledger objects with their native whole comparisons. -/
abbrev Models (R : Type u) [CommRing R] :=
  InducedCategory (SemanticDiagram (ledgerSpec R) R) (ledgerDiagram (R := R))

/-- Read an independent whole ledger as its primitive operation tables. -/
def objects : Models R ≃ Record R := records

/-- A hom in either presentation gives the same four-sort native comparison. -/
def nativeArrows (G H : Record R) : (G ⟶ H) ≃ (objects.symm G ⟶ objects.symm H) :=
  (whole (records.symm G) (records.symm H)).trans
    (InducedCategory.homEquiv (F := ledgerDiagram (R := R))
      (X := objects.symm G) (Y := objects.symm H)).symm

/-- Compare on the original split state to check identity and composition.
The other three state roles are fixed by the native diagrams. -/
def assemble (R : Type u) [CommRing R] : Record R ⥤ Models R where
  obj := objects.symm
  map {G H} := nativeArrows G H
  map_id G := by
    apply InducedCategory.hom_ext
    apply Native.ext (D := records.symm G) (E := records.symm G)
    intro A _ _ v
    funext j
    exact congrFun (Graph.app_identity (R := R) A (fun k : Coord => v k.down)) ⟨j⟩
  map_comp {G H K} f g := by
    apply InducedCategory.hom_ext
    apply Native.ext (D := records.symm G) (E := records.symm K)
    intro A _ _ v
    funext j
    let p : Compare G.val.data H.val.data := f
    let q : Compare H.val.data K.val.data := g
    exact congrFun (Graph.app_comp p.val.hom.graph q.val.hom.graph A
      (fun k => v k.down)) ⟨j⟩

/-- Both hom round trips use the original comparisons, including their inverses. -/
def fullyFaithful (R : Type u) [CommRing R] : (assemble R).FullyFaithful where
  preimage {G H} := (nativeArrows G H).symm
  map_preimage {G H} := (nativeArrows G H).apply_symm_apply
  preimage_map {G H} := (nativeArrows G H).symm_apply_apply

/-- Example 22.6(1) on the whole groupoid, without choosing representatives. -/
def categoryIso (R : Type u) [CommRing R] : Cat.of (Models R) ≅ Cat.of (Record R) :=
  ReadingFunctor.iso (fullyFaithful R) objects
    objects.symm_apply_apply objects.apply_symm_apply

/-- The isomorphism uses the actual finite graph readings on objects. -/
theorem categoryIso_obj (D : LedgerLinearData R) :
    (categoryIso R).hom.toFunctor.obj D = records D := rfl

/-- Each extracted entry equals the split entry of the whole native GL family. -/
theorem native_matrix {G H : Record R} (f : G ⟶ H) (i j : Fin 2) :
    (arrows G H f).val.val ⟨i⟩ ⟨j⟩ =
      ((show Native (records.symm G) (records.symm H) from
        ((assemble R).map f).hom).matrices PUnit.unit .split).val i j := rfl

/-- The arithmetic comparison words of Part 3 recover exactly the graph comparisons. -/
def comparisonWords (D E : LedgerLinearData R) :
    (ledgerSyntax D ⟶ ledgerSyntax E) ≃ Compare D.val E.val :=
  (ledgerNativeHomEquiv D E).trans (whole D E).symm

/-- An invertible two-by-two matrix occurs as a comparison word precisely
when it obeys the three original commutation equations. -/
def wordMatrices (D E : LedgerLinearData R) :
    (ledgerSyntax D ⟶ ledgerSyntax E) ≃ Intertwiners D.val E.val :=
  (comparisonWords D E).trans (comparisons _ _)

/-- Fixing the basis tests the comparison on the two standard vectors over the
base ring. These are graph observations and do not presuppose a matrix. -/
def FixesBasis {G H : Record R} (f : G ⟶ H) : Prop :=
  let c : Compare G.val.data H.val.data := f
  ∀ j : Coord, c.val.hom.graph.app R (Pi.single j 1) = Pi.single j 1

/-- The two basis tests are equivalent to the identity matrix. -/
theorem fixesBasis_iff {G H : Record R} (f : G ⟶ H) :
    FixesBasis f ↔ (arrows G H f).val = 1 := by
  let c : Compare G.val.data H.val.data := f
  have val (i j : Coord) :
      c.val.hom.graph.app R (Pi.single j 1) i = (arrows G H f).val.val i j :=
    (matrix_basis c.val.hom.natural R j i).symm
  constructor
  · intro h
    apply Units.ext
    ext i j
    rw [← val, h j]
    simp only [Units.val_one, Matrix.one_apply, Pi.single_apply]
  · intro h j
    funext i
    rw [show (show Compare G.val.data H.val.data from f).val.hom.graph.app R
      (Pi.single j 1) i = _ from val i j, h]
    simp only [Units.val_one, Matrix.one_apply, Pi.single_apply]

/-- With the basis fixed, even the two endpoints coincide as whole finite
records. In particular there are no further identifications among the
two-parameter candidates. -/
theorem fixed_basis {G H : Record R} (f : G ⟶ H) (h : FixesBasis f) :
    ∃ e : G = H, f = eqToHom e := by
  have he := (fixesBasis_iff f).mp h
  have t := (arrows G H f).property
  rw [he] at t
  have e : G = H := Subtype.ext (Raw.equiv.symm.injective ((intertwines_one _ _).mp t))
  subst H
  exact ⟨rfl, (arrows _ _).injective (Subtype.ext (he.trans (arrows_id G).symm))⟩

end

end SHIGURE.Reconstruction.SplitLedger
