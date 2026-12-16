import Formal.SHIGURE.Part4.Ariadne.PastingClosure
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample

/-! # Actual coherence versus vanishing of the defect in Lemma 11.3

## Implementation notes

Use the two named edges from Setting 11.1 and the same arbitrary loop
as comparison. A round trip followed by cancellation gives an example
with nonzero defect and coherent three-cell. A second presentation
compares one application of a reflexive face with the empty script.
There coherence detects the chosen loop itself.
-/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The two oriented applications cancel as actual comparisons. -/
theorem round_trip (g : G) : (frame g).Coherent := by
  intro t
  change ((frame g).suffix () (loop true))⁻¹ * ((frame g).suffix () (loop true) * 1) = 1
  rw [mul_one, inv_mul_cancel]

/-- The result of Lemma 11.3 allows nonzero defects. -/
theorem closed_nonzero (g : G) (h : g ≠ 1) :
    (selection G).d2 cells (frame g).delta = 0 ∧ (frame g).delta () ≠ 0 :=
  ⟨(frame g).closed (round_trip g), fun e => h ((delta_iff g ()).mp e)⟩

/-- One face with equal paths but a separately specified comparison. -/
def reflexive : Faces.{0,0,0} (Quiver.SingleObj Bool) :=
  { faces with right := faces.left }

/-- Compare one application with the empty script. -/
def single : Cells.{0,0,0,0} (Quiver.SingleObj Bool) where
  toFaces := reflexive
  G := Unit
  start _ := vertex
  finish _ := vertex
  initial _ := word false
  final _ := word false
  upper _ :=
    letI := reflexive.steps vertex vertex
    let e : word false ⟶ word false := Step.positive (D := reflexive) () (loop false) (loop true)
    Quiver.Path.nil.cons e
  lower _ := @Quiver.Path.nil _ (reflexive.steps vertex vertex) (word false)

/-- The comparison with an empty script uses a finite presentation. -/
theorem single_isFinite : single.IsFinite :=
  ⟨cells_isFinite.vertices, cells_isFinite.edges, cells_isFinite.faces, cells_isFinite.triples⟩

/-- Use the same arbitrary group element for this new comparison. -/
def test (g : G) : Frame single (selection G) where
  bijective := edge_bijective G
  compare _ := (frame g).compare ()
  aligns _ := rfl
  central _ := (frame g).central ()

/-- The actual comparison along the suffix is the original automorphism. -/
theorem suffix_arrow (g : G) : arrow ((test g).suffix () (loop true)) = g := by
  have h := (test g).suffix_spec () (loop true)
  rw [path_eq_id, Category.id_comp, Category.comp_id] at h
  exact h

/-- A single application coheres with the empty script just for the identity loop. -/
theorem coherent_single (g : G) : (test g).Coherent ↔ g = 1 := by
  constructor
  · intro h
    have e := h ()
    change (test g).suffix () (loop true) * 1 = 1 at e
    rw [mul_one] at e
    exact (suffix_arrow g).symm.trans (congrArg arrow e)
  · intro h t
    change (test g).suffix () (loop true) * 1 = 1
    rw [mul_one]
    exact arrow_injective ((suffix_arrow g).trans h)

/-- Dropping the actual three-cell condition can break closure. -/
theorem not_closed (g : G) (h : g ≠ 1) :
    ¬ (test g).Coherent ∧ (selection G).d2 single (test g).delta ≠ 0 :=
  ⟨mt (coherent_single g).mp h, mt ((coherent_single g).mp ∘ (test g).coherent_iff.mpr) h⟩

end SHIGURE.Ariadne.ReferenceExample
