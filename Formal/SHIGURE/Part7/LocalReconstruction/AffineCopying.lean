import Formal.SHIGURE.Part7.LocalReconstruction.AffineTestReconstruction
import Formal.SHIGURE.Part7.LocalReconstruction.CopyingReconstruction

/-! # Locally split copying from test algebras (Theorem 22.2a)

## Implementation notes

Only the finite parts on test algebras are supplied. We form the
extension of their carriers and primitive entries constructed by dense
comparison. On the resulting test tables we ask for one cover with a
simultaneous native identification on each piece. This condition is
independent of the extension, and the Law tests are performed on the
given algebra tables themselves. Arrows in the full subcategory retain
all natural comparisons, without chosen splittings or descent data.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory AlgebraicGeometry SHIGURE.Copying SheafTables CopyingTables

universe u

noncomputable section

variable (R : CommRingCat.{u}) (T : Theory.{u})

/-- Assemble the finite algebra tables and extend their primitive entries
to matching sections on general tests. -/
def extendedTables (A : Diagram T.signature (topology R)) : TablesOn T.signature (Spec R) :=
  Diagram.read ((comparison R T.signature).inverse.obj A.assemble)

/-- Lie in the copying mode exactly when all primitive entries split
simultaneously on one cover and all Laws pass the original local tests. -/
def copying : ObjectProperty (Diagram T.signature (topology R)) :=
  fun A => Simultaneous T (extendedTables R T A) ∧ Diagram.laws T _ A

/-- The copying category on the algebras alone. -/
abbrev CopyingModels := (copying R T).FullSubcategory

/-- The corresponding conditions on the assembled affine-site structure. -/
def testConditions : ObjectProperty (SheafStructure T.signature (topology R)) :=
  fun A => Simultaneous T (Diagram.read ((comparison R T.signature).inverse.obj A)) ∧
    Diagram.semanticLaws T _ A

/-- Local evaluation of the Laws suffices for the assembled affine-site object. -/
theorem copying_iff (A : Diagram T.signature (topology R)) :
    copying R T A ↔ testConditions R T A.assemble :=
  and_congr Iff.rfl (Diagram.laws_iff T A)

/-- The splitting test is independent of the construction of an extension.
Any realization on the large site gives exactly the same test result. -/
theorem split_extension_iff (A : SheafStructure T.signature (topology R))
    (M : SheafStructure T.signature (relative R))
    (e : (comparison R T.signature).functor.obj M ≅ A) :
    Simultaneous T (Diagram.read ((comparison R T.signature).inverse.obj A)) ↔
      IsZariskiSplit T M := by
  rw [simultaneous_iff, Diagram.assemble_read]
  let E := comparison R T.signature
  let d := E.inverse.mapIso e.symm ≪≫ (E.unitIso.app M).symm
  exact ⟨split_of_iso T d, split_of_iso T d.symm⟩

/-- The two conditions are invariant under isomorphisms of affine structures. -/
theorem testConditions_stable {A B : SheafStructure T.signature (topology R)}
    (e : A ≅ B) (h : testConditions R T A) : testConditions R T B := by
  obtain ⟨hs, hl⟩ := h
  refine ⟨?_, fun n => SheafStructure.holdsLaw_of_iso e _ (hl n)⟩
  rw [simultaneous_iff, Diagram.assemble_read] at hs ⊢
  exact split_of_iso T ((comparison R T.signature).inverse.mapIso e) hs

/-- On a given ambient sheaf model the test conditions are precisely
Definition 4.1, including reflection of every Law. -/
theorem testConditions_iff (M : SheafStructure T.signature (relative R)) :
    testConditions R T (DenseTests.obj (spectrum R) (topology R) (relative R) M) ↔
      zariskiCopyingProperty T (Spec R) M :=
  and_congr (split_extension_iff R T _ M (Iso.refl _))
    (forall_congr' fun n => DenseTests.holds_iff (spectrum R) (topology R) (relative R) M (T.law n))

/-- Theorem 22.2a. Local splitting of the whole primitive presentation and
all the finite algebra tables recover the original copying model category. -/
def copyingEquivalence :
    (zariskiCopyingProperty T (Spec R)).FullSubcategory ≌ CopyingModels R T :=
  (DenseTests.restrictedEquivalence (spectrum R) (topology R) (relative R)
    (zariskiCopyingProperty T (Spec R)) (testConditions R T)
    (small_cover R) (testConditions_iff R T) (testConditions_stable R T)).trans
    (Cat.equivOfIso (Diagram.restrictedIso (copying R T) (testConditions R T) (copying_iff R T)))

/-- The underlying table object is exactly the ordinary algebra-test reading. -/
theorem copying_obj (M : (zariskiCopyingProperty T (Spec R)).FullSubcategory) :
    ((copyingEquivalence R T).functor.obj M).obj =
      (reconstruction R T.signature).functor.obj M.obj := rfl

/-- Every natural comparison of copying models is recovered without choosing
a common trivialization for the comparison. -/
def copyingHom (M N : (zariskiCopyingProperty T (Spec R)).FullSubcategory) :
    (M ⟶ N) ≃ ((copyingEquivalence R T).functor.obj M ⟶ (copyingEquivalence R T).functor.obj N) :=
  (copyingEquivalence R T).fullyFaithfulFunctor.homEquiv

/-- The same algebra tables present the public Part II coefficient-model category. -/
def coefficientMode {base : CoefficientRing.{u}} (S : CoefficientAlgebra base) :
    letI := S.scalars.ring
    (copyingMode base T).Models S ≌ CopyingModels (CommRingCat.of S.scalars.Carrier) T := by
  letI := S.scalars.ring
  exact (copyingModeModelEquivalence T S).trans (copyingEquivalence _ T)

end

end SHIGURE.Reconstruction.AffineTests
