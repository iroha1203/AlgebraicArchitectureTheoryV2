import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRealize

/-! # Admissible global primitive solutions of Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching Opposite Fragments
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {c : DeclarationCover U} [Preorder c.Index]
  {h : Filtered c} {S : c.Indexᵒᵖ ⥤ Type t} {L : Cat.{u,u+1}}
  (d : Readings h S L) (x : S.sections)

variable (T : Tests P) (R : Rules.{u,v} P)

/-- The original fixed data and local rules apply to the whole diagram. -/
def satisfies {W : DeclarationContext P} (F : L ⥤ Native W) : Prop :=
  (∀ A, fixed T (F.obj A) ∧ R.accepts (F.obj A)) ∧
  (∀ ⦃A B⦄ (f : A ⟶ B), fixedMap T (F.map f) ∧ R.allows (F.map f))

/-- The recovered diagram satisfies the same tests, on both objects and maps. -/
theorem Readings.valid (hv : R.visible c)
    (localTest : ∀ i, satisfies T R (d.read i (x.val (op i)))) :
    satisfies T R (d.global x) := by
  constructor
  · intro A
    apply (recover_fixed (d.cone x) T R hv A).mpr
    intro i
    rw [d.leg_eq]
    exact (localTest i).1 A
  · intro A B f
    apply (recover_allowed (d.cone x) T R hv f).mpr
    intro i
    rw [d.leg_eq]
    exact (localTest i).2 f

/-- A global solution of the original tests with each restriction
coming from the given set of solutions. -/
theorem Readings.exists_solution [∀ i, Nonempty (S.obj i)] [∀ i, Finite (S.obj i)]
    (hv : R.visible c) (localTest : ∀ i y, satisfies T R (d.read i y)) :
    ∃ F : L ⥤ Native U, satisfies T R F ∧
      ∃ a : S.sections, ∀ i,
        F ⋙ Selected.modelRestriction (c.subset i) = d.read i (a.val (op i)) := by
  obtain ⟨a,_⟩ := d.realization
  exact ⟨d.global a,d.valid a T R hv (fun i => localTest i _),a,d.global_at a⟩

end SHIGURE.Solutions
