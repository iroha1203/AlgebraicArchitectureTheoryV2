import Formal.SHIGURE.Part4.Ariadne.AffineGenerationCharts
import Formal.SHIGURE.Part4.Ariadne.AssemblyCharts

/-! # Building all local representations from primitive evaluations in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

open Assembly
universe l
variable {J : Type l} [FiniteDimensional k A] (fin : K.IsFinite)
  (fixed : ∀ f ∈ D.P.faces, faceDefect (table ∘ R) K c f = 0)
  (U : J → Closed K) (cover : Closed.Covers U)

/-- Generate the local systems, public relations, internal kernels,
and their sections before choosing any permission set. -/
def atlas : J → Chart k D (frame L R K c align) := by
  letI := finite L R
  exact members k (scalar L R) D _ ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed) fin U

/-- Every common occurrence is retained in the generated charts. -/
theorem atlas_external (i j : J) (hne : j ≠ i) :
    (atlas L R K c align D fin fixed U j).U.edges ⊆
      (atlas L R K c align D fin fixed U i).O := by
  letI := finite L R
  exact members_external k (scalar L R) D _
    ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed) fin U hne

/-- Generate and reconstruct the full table rows using the actual
sections chosen on this cover by Theorem 11.7. -/
def generatedRows :
    Glue (atlas L R K c align D fin fixed U) S ≃ Rows (table ∘ R) K c D S :=
  chartRows L R K c align D S _ (atlas_external L R K c align D fin fixed U) cover

/-- Reconstruct every comparison as a vertex vector test with the
same two recovered rows. -/
def generatedMoves (a b : Glue (atlas L R K c align D fin fixed U) S) :
    (a ⟶ b) ≃ Moves (table ∘ R) K D
      (generatedRows L R K c align D S fin fixed U cover a).val
      (generatedRows L R K c align D S fin fixed U cover b).val :=
  chartMoves L R K c align D S _ (atlas_external L R K c align D fin fixed U) cover a b

end SHIGURE.Ariadne.AffineTower
