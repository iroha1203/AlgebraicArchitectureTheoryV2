import Formal.SHIGURE.Part4.Ariadne.LevelStep

/-! # Recognition of a whole assembly step from the local computations -/

noncomputable section
namespace SHIGURE.Ariadne.Level
open Assembly Recode Reassemble CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {J : Type l} {I P : Type*}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)] [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (fin : K.IsFinite)
  (U : J → Closed K) (h : Closed.Covers U) (σ : J → I)
open BlockStep
variable (r : I → P)

/-- Recognition lemma for Theorem 11.7, step 4. Starting from the original
closed cover h, leaf assignment σ and parent map r, the local computations
on objects and arrows determine the comparison on the entire level.
No agreement on a preselected global solution is assumed. -/
theorem step_iff (S : Set L.Candidate)
    (F : Glue (nodes k lin L H e fin U σ) S ⥤ Glue (nodes k lin L H e fin U (r ∘ σ)) S) :
    F = changeTo (coding k lin L H e fin U h σ S) (coding k lin L H e fin U h (r ∘ σ) S) ↔
      ∀ a, F ⋙ member (nodes k lin L H e fin U (r ∘ σ)) S a =
        assembleAt k lin L H e fin U σ r a S := by
  constructor
  · rintro rfl a
    exact step k lin L H e fin U h σ r a S
  · intro g
    apply by_members (nodes k lin L H e fin U (r ∘ σ)) S
    intro a
    exact congrArg (fun T => T ⋙ ObjectProperty.ι
      ((nodes k lin L H e fin U (r ∘ σ) a).Allowed S))
        ((g a).trans (step k lin L H e fin U h σ r a S).symm)

end SHIGURE.Ariadne.Level
