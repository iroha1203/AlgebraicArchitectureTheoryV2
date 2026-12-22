import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialModelCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalCoefficientFamily

/-! # Coefficient change of local free polynomial models

## Implementation notes

The coefficient functor of Part 3 restricts each primitive and each state
comparison to tests over the new ring. We use both inverse functor equations
to transport the proofs of preservation. The pointwise formulas below show
that this construction is exactly restriction of the independent input
tables. In particular it retains the original ranks and sends the recovered
polynomials and comparison matrices to their entrywise images.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial

open CategoryTheory PolynomialRealizations

noncomputable section

variable {R S U : Type u} [CommRing R] [CommRing S] [CommRing U]

namespace Primitives

variable {σ : Signature.{u}} {rank : σ.SortType → ℕ}

/-- Restrict each original graph to the new test algebras, without changing any rank. -/
def change (G : Primitives R σ rank) (φ : R →+* S) : Primitives S σ rank where
  total f := (G.total f).change φ
  quantity q := (G.quantity q).change φ

/-- Direct graph restriction agrees with the Part 3 change of every primitive. -/
theorem read_change (G : Primitives R σ rank) (φ : R →+* S) :
    read (G.assemble.baseChange φ) = G.change φ := by
  apply Primitives.ext
  · funext f
    apply Graph.ext
    intro A x
    rw [read_total, Graph.app_read]
    exact ((G.total f).app_change φ A x).symm
  · funext q
    apply Graph.ext
    intro A x
    rw [read_quantity, Graph.app_read]
    exact ((G.quantity q).app_change φ A x).symm

/-- Assembly is natural at the level of the independent primitive structures. -/
theorem assemble_change (G : Primitives R σ rank) (φ : R →+* S) :
    (G.change φ).assemble = G.assemble.baseChange φ := by
  rw [← read_change, assemble_read]

end Primitives

namespace ModelTable

variable (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Coefficient change of the independent graph tables with their preservation proofs
transported by the actual coefficient functor. -/
def coefficients (φ : R →+* S) : ModelTable R T ⥤ ModelTable S T :=
  assembly R T ⋙ NaturalModels.coefficientChange T φ ⋙ reading S T

/-- Every test algebra and every primitive graph is restricted pointwise. -/
theorem coefficients_data (φ : R →+* S) (X : ModelTable R T) :
    ((coefficients T φ).obj X).data = X.data.change φ :=
  X.data.read_change φ

/-- The local coefficient functor preserves the entire original family of sort ranks. -/
theorem coefficients_rank (φ : R →+* S) (X : ModelTable R T) :
    ((coefficients T φ).obj X).rank = X.rank := rfl

/-- At every retained test, every comparison keeps its original values. -/
theorem coefficients_map_apply (φ : R →+* S) {X Y : ModelTable R T} (f : X ⟶ Y)
    (A : CommAlgCat.{u} S) (s : T.signature.SortType) (x : Fin (X.rank s) → A) :
    Hom.app ((coefficients T φ).map f) A s x =
      Hom.app f (Graph.restrictTest φ A) s x :=
  readHom_apply ((NaturalModels.coefficientChange T φ).map (Hom.assemble f)) A s x

/-- Every rectangular matrix of a reconstructed comparison changes entrywise. -/
theorem coefficients_matrices (φ : R →+* S) {X Y : ModelTable R T} (f : X ⟶ Y) :
    (Hom.assemble ((coefficients T φ).map f)).val.matrices =
      (Hom.assemble f).val.matrices.map φ := by
  let g := (NaturalModels.coefficientChange T φ).map (Hom.assemble f)
  have e : (Hom.assemble ((coefficients T φ).map f)).val = g.val := by
    apply NaturalLinearStateFamily.ext
    intro A _ _ s x
    exact readHom_apply g A s x
  rw [e]
  exact NaturalModels.coefficientChange_map_matrices T φ _

/-- Theorem 22.2a(3). Assembly and arbitrary coefficient change commute strictly. -/
theorem coefficients_assembly (φ : R →+* S) :
    coefficients T φ ⋙ assembly S T = assembly R T ⋙ NaturalModels.coefficientChange T φ := by
  rw [coefficients, Functor.assoc, Functor.assoc, reading_assembly, Functor.comp_id]

/-- Theorem 22.2a(3). Reading and arbitrary coefficient change commute strictly. -/
theorem reading_coefficients (φ : R →+* S) :
    reading R T ⋙ coefficients T φ = NaturalModels.coefficientChange T φ ⋙ reading S T := by
  rw [coefficients, ← Functor.assoc, reading_assembly, Functor.id_comp]

/-- The local unit comparison is the original one under both reconstructions. -/
theorem coefficients_id (R : Type u) [CommRing R] :
    coefficients T (RingHom.id R) = 𝟭 (ModelTable R T) := by
  rw [coefficients, NaturalModels.coefficientChange_id, Functor.id_comp, assembly_reading]

/-- The local composition comparison agrees with the Part 3 comparison on all arrows. -/
theorem coefficients_comp (φ : R →+* S) (ψ : S →+* U) :
    coefficients T φ ⋙ coefficients T ψ = coefficients T (ψ.comp φ) := by
  rw [coefficients, Functor.assoc, Functor.assoc, reading_coefficients,
    ← Functor.assoc (NaturalModels.coefficientChange T φ) (NaturalModels.coefficientChange T ψ),
    NaturalModels.coefficientChange_comp]
  rfl

end ModelTable

end

end SHIGURE.Reconstruction.Polynomial
