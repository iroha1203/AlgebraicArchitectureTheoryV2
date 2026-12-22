import Formal.SHIGURE.Part7.LocalReconstruction.SheafLawChange

/-! # Declaration restriction on all sheaf models of a theory

## Implementation notes

The occurrence hypothesis compares written Laws. Their satisfaction is
derived using the formula comparison of Chapter 4, including disjunction
and existential witnesses after passing to a cover. The selected declaration
contexts of Chapter 13 provide this hypothesis directly. All changes act
on the whole sheaf structure, without a choice of constant presentations.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying

universe u

noncomputable section

namespace Diagram

variable {σ τ : Signature.{u}} (n : SignatureNames σ τ) (X : Scheme.{u})

/-- Reading and retyping commute on all primitive sheaf structures. -/
theorem reading_reduct :
    reading τ _ ⋙ reduct X n = restrictDeclarationsFunctor X n ⋙ reading σ _ :=
  ChangeTables.reading (iso τ _) (iso σ _) _

/-- The same declaration data are retained in the assembly direction. -/
theorem reduct_assembly :
    reduct X n ⋙ assembly σ _ = assembly τ _ ⋙ restrictDeclarationsFunctor X n :=
  ChangeTables.assembly (iso τ _) (iso σ _) _

end Diagram

namespace LawModels

variable {S T : Theory.{u}} (n : SignatureNames S.signature T.signature)
  (h : ∀ j, ∃ i, n.law (S.law j) = T.law i) (X : Scheme.{u})

/-- Restrict the semantic models to the retained occurrences of Laws. -/
def restriction : Structures T X ⥤ Structures S X :=
  (Diagram.semanticLaws S _).lift
    ((Diagram.semanticLaws T _).ι ⋙ restrictDeclarationsFunctor X n) (fun A j => by
      obtain ⟨i, e⟩ := h j
      apply (restrictDeclarations_holdsLaw_iff n A.obj (S.law j)).mpr
      rw [e]
      exact A.property i)

/-- Each morphism is restricted at its original declaration names. -/
theorem restriction_forget :
    restriction n h X ⋙ (Diagram.semanticLaws S _).ι =
      (Diagram.semanticLaws T _).ι ⋙ restrictDeclarationsFunctor X n := rfl

include h in
/-- The reindexed diagrams satisfy the small theory by the original local
interpretation of all its named occurrences. -/
theorem laws_reduct (A : Tables T X) :
    Diagram.laws S _ ((Diagram.reduct X n).obj A.obj) := by
  apply (Diagram.laws_iff S _).mpr
  change Diagram.semanticLaws S _ ((Diagram.reduct X n ⋙ Diagram.assembly _ _).obj A.obj)
  rw [Diagram.reduct_assembly]
  exact ((restriction n h X).obj ((assembly T X).obj A)).property

/-- Select any written family of Laws in the local sheaf models. -/
def reduct : Tables T X ⥤ Tables S X :=
  (Diagram.laws S _).lift ((Diagram.laws T _).ι ⋙ Diagram.reduct X n) (laws_reduct n h X)

/-- The retyping functor keeps all selected tables and all their comparisons. -/
theorem reduct_forget :
    reduct n h X ⋙ (Diagram.laws S _).ι = (Diagram.laws T _).ι ⋙ Diagram.reduct X n := rfl

/-- Theorem 22.2a for reading the retained declarations of a Law model. -/
theorem reading_reduct :
    reading T X ⋙ reduct n h X = restriction n h X ⋙ reading S X := by
  apply into_full (Diagram.laws S _)
  rw [Functor.assoc, reduct_forget, ← Functor.assoc, reading_forget, Functor.assoc,
    Diagram.reading_reduct, Functor.assoc (restriction n h X), reading_forget,
    ← Functor.assoc (restriction n h X), restriction_forget, Functor.assoc]

/-- Assembly recovers the given restriction on native models. -/
theorem reduct_assembly :
    reduct n h X ⋙ assembly S X = assembly T X ⋙ restriction n h X := by
  apply into_full (Diagram.semanticLaws S _)
  rw [Functor.assoc, assembly_forget, ← Functor.assoc, reduct_forget, Functor.assoc,
    Diagram.reduct_assembly, Functor.assoc (assembly T X), restriction_forget,
    ← Functor.assoc (assembly T X), assembly_forget, Functor.assoc]

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The original restriction comparison on the two full subcategories. -/
def restrictionChange :
    restriction n h X ⋙ change S f ≅ change T f ⋙ restriction n h Y :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk _ ((restrictDeclarations_changeIso f n).app A.obj))
    (fun m => ObjectProperty.hom_ext _ ((restrictDeclarations_changeIso f n).hom.naturality m.hom))

/-- The mixed square on Law tables is induced by the same comparison
on the underlying primitive sheaf diagrams. -/
def primitiveComparison :
    (reduct n h X ⋙ pull S f) ⋙ (Diagram.laws S _).ι ≅
      (pull T f ⋙ reduct n h Y) ⋙ (Diagram.laws S _).ι := by
  rw [Functor.assoc, pull_forget, ← Functor.assoc, reduct_forget, Functor.assoc,
    Functor.assoc (pull T f), reduct_forget, ← Functor.assoc (pull T f), pull_forget, Functor.assoc]
  exact Functor.isoWhiskerLeft (Diagram.laws T _).ι (Diagram.reductChange f n)

/-- Lift the comparison to the retyped Law tests on all sheaf diagrams. -/
def reductChange : reduct n h X ⋙ pull S f ≅ pull T f ⋙ reduct n h Y :=
  ((Diagram.laws S _).fullyFaithfulι.whiskeringRight (Tables T X)).preimageIso
    (primitiveComparison n h f)

/-- The lift recovers precisely the original comparison on primitive tables. -/
theorem reductChange_forget :
    Functor.isoWhiskerRight (reductChange n h f) (Diagram.laws S _).ι =
      primitiveComparison n h f :=
  (((Diagram.laws S _).fullyFaithfulι.whiskeringRight (Tables T X)).isoEquiv
    (X := reduct n h X ⋙ pull S f) (Y := pull T f ⋙ reduct n h Y)).apply_symm_apply
    (primitiveComparison n h f)

open DeclarationContext.Selected

/-- Declaration contexts give both the selected names and all required
Law occurrences, including the retyping of the free sort list. -/
theorem selected_laws {P : PrimitivePresentation.{u}} {V U : DeclarationContext P} (inside : V ≤ U) :
    ∀ j, ∃ i, (namesOfLE inside).law ((theory V).law j) = (theory U).law i :=
  fun j => ⟨requiredNameOfLE inside j, namesOfLE_requiredLaw inside j⟩

end LawModels
end
end SHIGURE.Reconstruction.SheafTables
