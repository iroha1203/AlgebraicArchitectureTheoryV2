import Formal.SHIGURE.Part4.Ariadne.TreeRun

/-! # The actual groupoid and the result of a whole assembly tree -/

noncomputable section
namespace SHIGURE.Ariadne.Tree
open Level Assembly Recode Reassemble CategoryTheory Quiver
universe b l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l} {I P Q : Type b}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (h : Closed.Covers U) (S : Set L.Candidate) {σ : J → I} {τ : J → P}

/-- Theorem 11.7, step 4. For a closed cover h of the finite cells,
encoding real repairs at the leaves and carrying out all assemblies
gives the coordinates at the final level. -/
theorem encode (t : Forest σ τ) :
    (coding k lin L H e fin U h σ S).put ⋙ (route k lin L H e fin U h S t).run =
      (coding k lin L H e fin U h τ S).put := by
  rw [Path.direct]
  change ((coding k lin L H e fin U h σ S).put ⋙ (coding k lin L H e fin U h σ S).get) ⋙
    (coding k lin L H e fin U h τ S).put = _
  rw [Coding.put_get]
  rfl

/-- Theorem 11.7, step 4. The two functors of (11.8) for a prescribed assembly order, including
the full composition of comparisons in the forward direction. -/
theorem inverse (t : Forest σ τ) :
    let F := (coding k lin L H e fin U h σ S).put ⋙ (route k lin L H e fin U h S t).run
    let G := (coding k lin L H e fin U h τ S).get
    (F ⋙ G = 𝟭 _) ∧ (G ⋙ F = 𝟭 _) := by
  dsimp only
  rw [encode]
  exact ⟨Coding.put_get _, Coding.get_put _⟩

end SHIGURE.Ariadne.Tree
