import Formal.SHIGURE.Part7.LocalReconstruction.QuotientBaseChange
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialComparisons

/-! # Designated ambient linear comparisons on equation carriers

## Implementation notes

When an original comparison includes an ambient linear map, the graph
on solutions alone can lose matrix entries. Theorem 22.2a(3) therefore
retains the complete ambient linear table as well as its factorization.
The equivalence below first recovers the rectangular matrix from all
ambient inputs. The sole condition on that matrix is then evaluated in
the source coordinate quotient. This order also handles a zero rank.
-/

universe u

namespace SHIGURE.Reconstruction.Equation

open Polynomial ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S] {P Q U : Presentation R}

/-- Evaluate a lifted linear graph on the actual finite coordinates of the ambient space. -/
def unlift {m n : ℕ} (F : LinearGraph R (ULift.{u} (Fin m)) (ULift.{u} (Fin n))) :
    Polynomial.Graph R (Fin m) (Fin n) where
  table := MapTable.read fun A x j => F.graph.app A (fun i => x i.down) ⟨j⟩
  naturality f x j := by
    rw [MapTable.apply_read, MapTable.apply_read]
    exact F.graph.naturality f _ _

/-- Unlifting leaves every actual value of the comparison unchanged. -/
theorem unlift_app {m n : ℕ} (F : LinearGraph R (ULift.{u} (Fin m)) (ULift.{u} (Fin n)))
    (A : CommAlgCat.{u} R) (x : Fin m → A) :
    (unlift F).app A x = fun j => F.graph.app A (fun i => x i.down) ⟨j⟩ := by
  change (unlift F).table.apply A x = _
  rw [unlift, MapTable.apply_read]

/-- A retained linear comparison has both its ambient graph and its graph on solutions. -/
structure LinearAmbient (P Q : Presentation R) where
  /-- Every ambient input is tested, with linearity on each algebra. -/
  linear : LinearGraph R (ULift.{u} (Fin P.rank)) (ULift.{u} (Fin Q.rank))
  /-- The actual comparison on solutions of the primitive equations. -/
  restricted : Graph P Q
  /-- Agreement on every solution tuple. -/
  factor : restricted.Factors (unlift linear)

namespace LinearAmbient

/-- If the ambient graph is fixed, its comparison on solutions is determined. -/
@[ext] theorem ext {F G : LinearAmbient P Q} (h : F.linear = G.linear) : F = G := by
  obtain ⟨f, g, hg⟩ := F
  obtain ⟨f', g', hg'⟩ := G
  change f = f' at h
  subst f'
  cases hg.unique hg'
  rfl

/-- The matrix condition uses only the generic tuple and the named equations. -/
def Admissible (P Q : Presentation R)
    (M : Matrix (ULift.{u} (Fin Q.rank)) (ULift.{u} (Fin P.rank)) R) : Prop :=
  Q.Holds ((unlift (LinearGraph.matrices M)).app P.Coord P.universal.val)

/-- Testing the ambient matrix of a given graph reduces to one tuple of coordinates. -/
theorem admissible_iff_generic (P Q : Presentation R)
    (F : LinearGraph R (ULift.{u} (Fin P.rank)) (ULift.{u} (Fin Q.rank))) :
    Admissible P Q (LinearGraph.matrices.symm F) ↔
      Q.Holds ((unlift F).app P.Coord P.universal.val) := by
  rw [Admissible, Equiv.apply_symm_apply]

/-- The universal condition checks the image of every solution over every test algebra. -/
theorem admissible_iff_points (P Q : Presentation R)
    (F : LinearGraph R (ULift.{u} (Fin P.rank)) (ULift.{u} (Fin Q.rank))) :
    Admissible P Q (LinearGraph.matrices.symm F) ↔
      ∀ (A : CommAlgCat.{u} R) (x : P.Point A), Q.Holds ((unlift F).app A x.val) := by
  rw [admissible_iff_generic, ← Graph.exists_factors_iff]
  constructor
  · rintro ⟨G, h⟩ A x
    rw [h A x]
    exact (G.app A x).property
  · intro h
    exact (Graph.exists_factors_iff P Q _).mpr (h (CommAlgCat.of R P.Coord) P.universal)

/-- For a prescribed ambient comparison there is exactly one full record
if and only if the matrix passes the universal test. -/
theorem unique_record_iff (P Q : Presentation R)
    (F : LinearGraph R (ULift.{u} (Fin P.rank)) (ULift.{u} (Fin Q.rank))) :
    (∃! W : LinearAmbient P Q, W.linear = F) ↔
      Admissible P Q (LinearGraph.matrices.symm F) := by
  rw [admissible_iff_generic, ← Graph.exists_factors_iff]
  constructor
  · intro h
    obtain ⟨W, rfl⟩ := h.exists
    exact ⟨W.restricted, W.factor⟩
  · rintro ⟨G, h⟩
    exact ⟨⟨F, G, h⟩, rfl, fun _ hw => ext hw⟩

/-- Theorem 22.2a(3). The complete comparison data are equivalent to the
ambient matrix carrying the universal input into the target solution set. -/
def equiv (P Q : Presentation R) :
    LinearAmbient P Q ≃ {M // Admissible P Q M} where
  toFun F := ⟨LinearGraph.matrices.symm F.linear, by
    rw [Admissible, Equiv.apply_symm_apply]
    exact (Graph.exists_factors_iff P Q _).mp ⟨F.restricted, F.factor⟩⟩
  invFun M :=
    let h := (Graph.exists_factors_iff P Q _).mpr M.property
    ⟨LinearGraph.matrices M.val, h.choose, h.choose_spec⟩
  left_inv F := ext (Equiv.apply_symm_apply _ _)
  right_inv M := Subtype.ext (Equiv.symm_apply_apply _ _)

/-- The identity comparison keeps the ambient and solution diagonals simultaneously. -/
def identity (P : Presentation R) : LinearAmbient P P where
  linear := LinearGraph.identity R _
  restricted := Graph.identity P
  factor A x := by
    rw [unlift_app, Graph.app_identity]
    simp only [LinearGraph.identity_graph, Polynomial.Graph.app_identity]

/-- Both ambient and restricted comparisons compose by the original graph relations. -/
def comp (F : LinearAmbient P Q) (G : LinearAmbient Q U) : LinearAmbient P U where
  linear := F.linear.comp G.linear
  restricted := F.restricted.comp G.restricted
  factor A x := by
    have hF := F.factor A x
    rw [unlift_app] at hF
    rw [Graph.app_comp, ← G.factor, ← hF, unlift_app, unlift_app]
    simp only [LinearGraph.comp_graph, Polynomial.Graph.app_comp]

/-- Arbitrary coefficient change preserves the agreement of the two comparison tables. -/
def change (F : LinearAmbient P Q) (φ : R →+* S) : LinearAmbient (P.change φ) (Q.change φ) where
  linear := F.linear.change φ
  restricted := F.restricted.change φ
  factor := by
    have e : unlift (F.linear.change φ) = (unlift F.linear).change φ := by
      apply Polynomial.Graph.ext
      intro A x
      rw [unlift_app, Polynomial.Graph.app_change, unlift_app]
      simp only [LinearGraph.change_graph, Polynomial.Graph.app_change]
    rw [e]
    exact F.factor.change φ

/-- The entire matrix, including entries invisible on the solutions, changes entrywise. -/
theorem matrix_change (F : LinearAmbient P Q) (φ : R →+* S)
    (i : Fin Q.rank) (j : Fin P.rank) :
    extractMatrix (F.change φ).linear.natural ⟨i⟩ ⟨j⟩ =
      φ (extractMatrix F.linear.natural ⟨i⟩ ⟨j⟩) :=
  F.linear.matrix_change φ _ _

/-- Matrix admissibility passes forward along every ring map, even when
some entries vanish. The construction uses the restricted test algebras. -/
theorem Admissible.change {M : Matrix (ULift.{u} (Fin Q.rank)) (ULift.{u} (Fin P.rank)) R}
    (h : Admissible P Q M) (φ : R →+* S) :
    Admissible (P.change φ) (Q.change φ) (M.map φ) := by
  obtain ⟨W, hW⟩ := (equiv P Q).surjective ⟨M, h⟩
  have m : LinearGraph.matrices.symm W.linear = M := congrArg Subtype.val hW
  have n : LinearGraph.matrices.symm (W.change φ).linear = M.map φ := by
    rw [← m]
    ext i j
    exact W.matrix_change φ i.down j.down
  rw [← n]
  exact ((equiv _ _) (W.change φ)).property

end LinearAmbient

end

end SHIGURE.Reconstruction.Equation
