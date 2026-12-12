import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateQuotedChange

/-! # Reflecting identities through the two quotation squares

## Implementation notes

An index arrow can act trivially on the columns. Use
naturality of quotation at the original arrow, rather than
faithfulness of its action on names.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- Theorem 8.6. Requoting at both ends of a change preserves
nonidentity whenever the actual array change detects it. -/
theorem quotedChange_nonidentity
    (Q : A ⥤ B) (N : B ⥤ A) (h : Q ⋙ N ≅ 𝟭 A)
    (V : C ⥤ D) (R : D ⥤ C) (k : V ⋙ R ≅ 𝟭 C)
    (F : A ⥤ C) (P : B ⥤ D) (hp : P = quotedChange (N ⋙ F) V)
    {a : A} (m : a ⟶ a) (hm : F.map m ≠ 𝟙 _) :
    P.map (Q.map m) ≠ 𝟙 _ := by
  subst P
  intro e
  let iso := quotedChangeSquare ((Q ⋙ N) ⋙ F) V R k (𝟭 C) F
    (Functor.isoWhiskerRight h F)
  have t := iso.hom.naturality m
  change R.map ((quotedChange (N ⋙ F) V).map (Q.map m)) ≫ iso.hom.app a =
    iso.hom.app a ≫ F.map m at t
  rw [e, R.map_id, Category.id_comp] at t
  exact hm ((cancel_epi (iso.hom.app a)).mp (t.symm.trans (Category.comp_id _).symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
