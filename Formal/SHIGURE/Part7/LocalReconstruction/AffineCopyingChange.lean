import Formal.SHIGURE.Part7.LocalReconstruction.AffineCopying
import Formal.SHIGURE.Part7.LocalReconstruction.AffineTestChange
import Formal.SHIGURE.Part7.LocalReconstruction.SheafLawChange

/-! # Coefficient change on copying tables of algebras (Theorem 22.2a)

## Implementation notes

Reindex the algebra tables first. To check that one simultaneous local
splitting remains available, compare with an extension to the relative
site, pull back its covering family, and restrict it to the new tests.
The choice of extension is only used in the proof. All arrows retain
their original graphs on the new tests, and the comparison squares are
equalities of functors.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying SheafTables

universe u

noncomputable section

variable (T : Theory.{u}) {R S D : CommRingCat.{u}}

/-- A given localization is unchanged when retaining an algebra with a
different structural map. The comparison uses the identity of the localized ring. -/
theorem basic_change (g : R ⟶ S) (U : Site S) (a : ring U)
    (P : Sieve ((base g).obj U)) :
    P ((base g).map (basic U a)) ↔ P (basic ((base g).obj U) a) := by
  let i : (away ((base g).obj U) a).unop ≅ ((base g).obj (away U a)).unop :=
    Under.isoMk (Iso.refl _)
      ((Category.comp_id ((g ≫ U.unop.hom) ≫ localization U a)).trans
        (Category.assoc g U.unop.hom (localization U a)))
  constructor
  · intro h
    have he : i.inv.op ≫ (base g).map (basic U a) = basic ((base g).obj U) a := by
      apply Quiver.Hom.unop_inj
      apply Under.UnderMorphism.ext
      exact Category.comp_id (localization U a)
    exact he ▸ P.downward_closed h i.inv.op
  · intro h
    have he : i.hom.op ≫ basic ((base g).obj U) a = (base g).map (basic U a) := by
      apply Quiver.Hom.unop_inj
      apply Under.UnderMorphism.ext
      exact Category.comp_id (localization U a)
    exact he ▸ P.downward_closed h i.hom.op

/-- Principal families detect covering in both descriptions of the test ring. -/
theorem base_covers (g : R ⟶ S) :
    DenseTests.DetectsCovers (base g) (topology S) (topology R) := by
  intro U P Q h
  rw [principal_basis, principal_basis]
  exact exists_congr fun s => and_congr Iff.rfl (forall_congr' fun a =>
    (h _ (basic U a.val)).trans (basic_change g U a.val Q))

/-- All local formula evaluations on the algebra tables agree with
the evaluations on the retained tests. -/
theorem pull_formula {σ : Signature.{u}} (g : R ⟶ S) (A : Diagram σ (topology R))
    {Γ : List σ.SortType} (p : Formula σ Γ) (U : Site S)
    (x : A.Sections Γ (op ((base g).obj U))) :
    ((pull σ g).obj A).formula p (op U) x ↔ A.formula p (op ((base g).obj U)) x :=
  (Diagram.read_formula ((coefficient σ g).obj A.assemble) p _ x).trans
    ((DenseTests.formula_iff_of_cover _ _ _ (base_covers g) A.assemble p U x).trans
      (A.formula_iff _ _ _).symm)

/-- Restricting to copying models leaves the algebra reading unchanged. -/
theorem copying_reading (R : CommRingCat.{u}) :
    (copyingEquivalence R T).functor ⋙ (copying R T).ι =
      (zariskiCopyingProperty T (Spec R)).ι ⋙ readTests T.signature R := by
  let F := DenseTests.restricted (spectrum R) (topology R) (relative R)
    (zariskiCopyingProperty T (Spec R)) (testConditions R T) (testConditions_iff R T)
  exact congrArg (fun G => F ⋙ G)
    (CopyingTables.reading_forget (copying R T) (testConditions R T) (copying_iff R T))

/-- The test conditions survive restriction of coefficients. The relative
proof pulls back one splitting cover for the whole structure. -/
theorem testConditions_change (g : R ⟶ S) {A : SheafStructure T.signature (topology R)}
    (h : testConditions R T A) : testConditions S T ((coefficient T.signature g).obj A) := by
  obtain ⟨M, ⟨e⟩⟩ := DenseTests.structure_surjective (spectrum R) (topology R) (relative R)
    (small_cover R) A
  have hm := (testConditions_iff R T M).mp (testConditions_stable R T e.symm h)
  apply testConditions_stable S T ((coefficient T.signature g).mapIso e)
  have he := Functor.congr_obj (coefficient_square T.signature g) M
  refine (congrArg (testConditions S T) he).mpr ?_
  exact (testConditions_iff S T _).mpr
    ((restrictCopyingCoefficients T (Spec.map g)).obj ⟨M, hm⟩).property

/-- This check on the affine test site gives exactly the required property of tables. -/
theorem copying_change (g : R ⟶ S) {A : Diagram T.signature (topology R)}
    (h : copying R T A) : copying S T ((pull T.signature g).obj A) := by
  apply (copying_iff S T _).mpr
  change testConditions S T (Diagram.read ((coefficient T.signature g).obj A.assemble)).assemble
  rw [Diagram.assemble_read]
  exact testConditions_change T g ((copying_iff R T A).mp h)

/-- The change of coefficients on the original algebra tables of copying models. -/
def pullCopying (g : R ⟶ S) : CopyingModels R T ⥤ CopyingModels S T :=
  (copying S T).lift ((copying R T).ι ⋙ pull T.signature g)
    (fun A => copying_change T g A.property)

/-- The coefficient functor retains the full maps, including those which
are only locally given by native maps. -/
theorem pullCopying_forget (g : R ⟶ S) :
    pullCopying T g ⋙ (copying S T).ι = (copying R T).ι ⋙ pull T.signature g := rfl

/-- The unit comparison on copying algebra tables is strict. -/
theorem pullCopying_id (R : CommRingCat.{u}) : pullCopying T (𝟙 R) = 𝟭 _ := by
  apply into_full (copying R T)
  rw [pullCopying_forget, pull_id]
  rfl

/-- Iterating two changes gives the same functor as their composite. -/
theorem pullCopying_comp (f : R ⟶ S) (g : S ⟶ D) :
    pullCopying T f ⋙ pullCopying T g = pullCopying T (f ≫ g) := by
  apply into_full (copying D T)
  rw [Functor.assoc, pullCopying_forget, ← Functor.assoc, pullCopying_forget,
    Functor.assoc, pull_comp, pullCopying_forget]

/-- Theorem 22.2a. The equivalence from all relative copying models to
algebra tests intertwines the two coefficient changes, on every arrow. -/
theorem copying_reading_pull (g : R ⟶ S) :
    (copyingEquivalence R T).functor ⋙ pullCopying T g =
      restrictCopyingCoefficients T (Spec.map g) ⋙ (copyingEquivalence S T).functor := by
  apply into_full (copying S T)
  rw [Functor.assoc, pullCopying_forget, ← Functor.assoc, copying_reading,
    Functor.assoc, reading_pull, Functor.assoc (restrictCopyingCoefficients T (Spec.map g)),
    copying_reading]
  rfl

end

end SHIGURE.Reconstruction.AffineTests
