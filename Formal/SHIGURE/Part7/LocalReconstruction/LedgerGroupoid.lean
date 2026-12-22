import Formal.SHIGURE.Part7.LocalReconstruction.LedgerGraphs
import Formal.SHIGURE.Part7.LocalReconstruction.LedgerComparisons

/-! # Composition and inverses of all split ledger comparisons

## Implementation notes

The groupoid uses the graph records and actual relational composition on
the split state. Equality of graphs can be checked after the faithful
matrix extraction. The resulting bijections on objects and each hom send
composition to multiplication in function order, also for automorphisms.
The recorded transitions refer to the original external parameter and
the actual action at each test algebra.
-/

universe u

namespace SHIGURE.Reconstruction.SplitLedger

open CategoryTheory Polynomial SemanticChanges SemanticChanges.CompletionCandidates
  ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

namespace StateIso

/-- The state diagonal, with itself as inverse. -/
def refl (R : Type u) [CommRing R] : StateIso R := by
  let I := LinearGraph.identity R Coord
  have h : I.comp I = I := by
    apply matrix_injective
    rw [matrix_comp]
    simp only [I, matrix_id, one_mul]
  exact ⟨I, I, h, h⟩

/-- Reverse a comparison by exchanging the two observed graphs. -/
def symm (f : StateIso R) : StateIso R := ⟨f.inv, f.hom, f.inv_hom, f.hom_inv⟩

/-- Relational composition, using the opposite order on the inverse graphs. -/
def trans (f g : StateIso R) : StateIso R where
  hom := f.hom.comp g.hom
  inv := g.inv.comp f.inv
  hom_inv := by
    apply matrix_injective
    rw [matrix_comp, matrix_comp, matrix_comp, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrix g.inv), ← matrix_comp, g.hom_inv, matrix_id, Matrix.one_mul,
      ← matrix_comp, f.hom_inv, matrix_id]
  inv_hom := by
    apply matrix_injective
    rw [matrix_comp, matrix_comp, matrix_comp, Matrix.mul_assoc,
      ← Matrix.mul_assoc (matrix f.hom), ← matrix_comp, f.inv_hom, matrix_id, Matrix.one_mul,
      ← matrix_comp, g.inv_hom, matrix_id]

/-- The state diagonal is the unit matrix.
Simplification replaces the unit of a reflexive comparison by one. -/
@[simp] theorem unit_refl : (refl R).unit = 1 := Units.ext matrix_id

/-- Reversing the direction inverts the unit matrix.
Simplification pushes the unit projection through reversal to the given comparison. -/
@[simp] theorem unit_symm (f : StateIso R) : f.symm.unit = f.unit⁻¹ := rfl

/-- The second state map is applied last and becomes the left matrix factor.
Simplification pushes the unit projection through composition to the two factors. -/
@[simp] theorem unit_trans (f g : StateIso R) : (f.trans g).unit = g.unit * f.unit :=
  Units.ext (matrix_comp f.hom g.hom)

end StateIso

namespace Compare

variable {D E F H : LedgerRawData R}

/-- Units already determine equality of all comparison tests. -/
theorem ext {f g : Compare D E} (h : f.val.unit = g.val.unit) : f = g :=
  Subtype.ext (StateIso.equiv.injective h)

/-- The diagonal commutes with all three maps. -/
def refl (D : LedgerRawData R) : Compare D D := by
  refine ⟨StateIso.refl R, (commutes_iff _ _ _).mpr ?_⟩
  rw [StateIso.unit_refl, intertwines_one]

/-- Reversal preserves all three matrix conditions. -/
def symm (f : Compare D E) : Compare E D := by
  refine ⟨f.val.symm, (commutes_iff _ _ _).mpr ?_⟩
  obtain ⟨p, i, j⟩ := (commutes_iff _ _ _).mp f.property
  rw [StateIso.unit_symm]
  refine ⟨?_, ?_, ?_⟩
  · rw [← p, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  · rw [← i, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  · rw [← j, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- The three commuting diagrams paste along the very same intermediate ledger. -/
def trans (f : Compare D E) (g : Compare E F) : Compare D F := by
  refine ⟨f.val.trans g.val, (commutes_iff _ _ _).mpr ?_⟩
  obtain ⟨p, i, j⟩ := (commutes_iff _ _ _).mp f.property
  obtain ⟨p', i', j'⟩ := (commutes_iff _ _ _).mp g.property
  rw [StateIso.unit_trans]
  refine ⟨?_, ?_, ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, p', p]
  · rw [Units.val_mul, Matrix.mul_assoc, i, i']
  · rw [Units.val_mul, Matrix.mul_assoc, j, j']

end Compare

/-- The graph comparisons form a groupoid under relational composition. -/
instance : Groupoid (Record R) where
  Hom G H := Compare G.val.data H.val.data
  id G := Compare.refl G.val.data
  comp f g := Compare.trans f g
  id_comp f := Compare.ext (by simp only [Compare.refl, Compare.trans, StateIso.unit_trans,
    StateIso.unit_refl, mul_one])
  comp_id f := Compare.ext (by simp only [Compare.refl, Compare.trans, StateIso.unit_trans,
    StateIso.unit_refl, one_mul])
  assoc f g h := Compare.ext (by simp only [Compare.trans, StateIso.unit_trans, mul_assoc])
  inv f := Compare.symm f
  inv_comp f := Compare.ext (by simp only [Compare.symm, Compare.trans, Compare.refl,
    StateIso.unit_trans, StateIso.unit_symm, StateIso.unit_refl, mul_inv_cancel])
  comp_inv f := Compare.ext (by simp only [Compare.symm, Compare.trans, Compare.refl,
    StateIso.unit_trans, StateIso.unit_symm, StateIso.unit_refl, inv_mul_cancel])

variable {G H K : Record R}

/-- Every invertible intertwiner gives a unique arrow between the corresponding tables. -/
def arrows (G H : Record R) : (G ⟶ H) ≃ Intertwiners G.val.data H.val.data :=
  comparisons _ _

/-- The identity comparison is sent to the identity matrix. -/
theorem arrows_id (G : Record R) : (arrows G G (𝟙 G)).val = 1 := StateIso.unit_refl

/-- The bijections on homs preserve every composite, including loops. -/
theorem arrows_comp (f : G ⟶ H) (g : H ⟶ K) :
    (arrows G K (f ≫ g)).val = (arrows H K g).val * (arrows G H f).val :=
  StateIso.unit_trans _ _

/-- Inverse comparisons read back as the actual inverse matrix. -/
theorem arrows_inv (f : G ⟶ H) :
    (arrows H G (Groupoid.inv f)).val = (arrows G H f).val⁻¹ := rfl

/-- The comparison graph commutes with each recorded state transition at every input. -/
theorem arrow_step (f : G ⟶ H) (A : CommAlgCat.{u} R)
    (v : Fin 2 → A) (op : CopyingLedgerExamples.OperationName.{u}) (a : A) :
    act f.val.hom A (G.val.steps.apply (A, op) (v, a)) =
      H.val.steps.apply (A, op) (act f.val.hom A v, a) := by
  rw [G.val.step A op v a, H.val.step A op _ a]
  exact (((commutes_steps _ _ _).mp f.property) A v).2 op a

namespace Restriction

variable (φ : R →+* S)

/-- Base change preserves both actual operation equations over every ring. -/
def object (G : Record R) : Record S := by
  refine ⟨G.val.change φ, ?_⟩
  obtain ⟨h, k⟩ := G.val.equations.mp G.property
  rw [Raw.equations, Raw.coefficients_change]
  simpa only [Function.comp_apply, map_mul, map_add, map_one, map_zero] using
    And.intro (congrArg φ h) (congrArg φ k)

/-- Restriction along a scalar map preserves relational composition of linear graphs. -/
private theorem comp {ι κ τ : Type u} (P : LinearGraph R ι κ) (Q : LinearGraph R κ τ) :
    (P.comp Q).change φ = (P.change φ).comp (Q.change φ) :=
  LinearGraph.ext (P.graph.comp_change Q.graph φ)

/-- Restriction of the diagonal is the diagonal on the new split state. -/
private theorem change_diagonal :
    (LinearGraph.identity R Coord).change φ = LinearGraph.identity S Coord := by
  apply LinearGraph.ext
  apply Graph.ext
  intro A x
  exact ((Graph.identity R Coord).app_change φ A x).trans
    ((Graph.app_identity (R := R) (Graph.restrictTest φ A) x).trans
      (Graph.app_identity (R := S) A x).symm)

/-- Restrict both graphs of a state isomorphism to the new test algebras. -/
def state (g : StateIso R) : StateIso S where
  hom := g.hom.change φ
  inv := g.inv.change φ
  hom_inv := by rw [← comp, g.hom_inv, change_diagonal]
  inv_hom := by rw [← comp, g.inv_hom, change_diagonal]

/-- The same diagrams commute after restricting their common test algebra. -/
def arrow (f : G ⟶ H) : object φ G ⟶ object φ H := by
  let c : Compare G.val.data H.val.data := f
  refine ⟨state φ c.val, ?_⟩
  change Commutes (G.val.change φ).data (H.val.change φ).data (c.val.hom.change φ)
  rw [Raw.data_change, Raw.data_change]
  obtain ⟨p, i, j⟩ := c.property
  refine ⟨?_, ?_, ?_⟩
  · simp only [LinearGraph.read_natural, ← comp, p]
  · simp only [LinearGraph.read_natural, ← comp, i]
  · simp only [LinearGraph.read_natural, ← comp, j]

/-- The operation tables and the entire groupoid of comparison graphs
are transported together, with the same intermediate tuple in composites. -/
def functor : Record R ⥤ Record S where
  obj := object φ
  map := arrow φ
  map_id _ := Subtype.ext (StateIso.ext (change_diagonal φ))
  map_comp _ _ := Subtype.ext (StateIso.ext (comp φ _ _))

/-- On all arrows, the measured entries restrict by the coefficient homomorphism. -/
theorem matrix_entry (f : G ⟶ H) (i j : Coord) :
    (arrows _ _ ((functor φ).map f)).val.val i j = φ ((arrows G H f).val.val i j) :=
  LinearGraph.matrix_change (show Compare G.val.data H.val.data from f).val.hom φ i j

end Restriction

end

end SHIGURE.Reconstruction.SplitLedger
