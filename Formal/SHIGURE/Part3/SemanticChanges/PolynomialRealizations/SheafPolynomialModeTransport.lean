import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTheoryFamily

/-! # Original polynomial theory transports on actual module carriers

The ordinary scheme row supplies the original compositor. Its canonical
object-equality transport reads as the identity on every carrier. The
original quotient-theory square reads as its forced target-sort transport.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite

/-- The ordinary-functor compositor used by the original polynomial row in
Setting 7.1 reads as its own object-equality transport. The row and its
endpoints are abstract, and ordinary functoriality supplies the equality. -/
theorem polynomialModeOrdinaryKappa_eq {I : Type*} [Category* I]
    (F : I ⥤ Cat.{u,u+1}) {A B C : I} (f : A ⟶ B) (g : B ⟶ C)
    (M : F.obj A) :
    (F.toPseudoFunctor'.mapComp f.toLoc g.toLoc).inv.toNatTrans.app M =
      eqToHom (congrArg (fun k : F.obj A ⟶ F.obj C => k.toFunctor.obj M)
        (F.map_comp f g).symm) := by
  rw [Functor.toPseudoFunctor'_mapComp]
  simp only [eqToIso.inv, Cat.eqToHom_app]

/-- Read the actual row compositor in the canonical object-equality transport
shape inferred by the ordinary-functor compositor lemma. -/
private theorem polynomialModeActualRowKappa_eq {X : Scheme.{u}}
    (P Q V : PolynomialTheory.{u})
    (f : op V ⟶ op Q) (g : op Q ⟶ op P)
    (B : (LocallyFreePolynomialModels.schemeRows.row (op X)).obj (op V)) :
    (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
      f.toLoc g.toLoc).inv.toNatTrans.app B) =
      eqToHom (congrArg (fun k => k.toFunctor.obj B)
        (Eq.symm ((LocallyFreePolynomialModels.schemeRows.row (op X)).map_comp f g))) :=
  polynomialModeOrdinaryKappa_eq
    (LocallyFreePolynomialModels.schemeRows.row (op X)) f g B

/-- The actual theory-row compositor is the identity on every original carrier. -/
theorem LocallyFreePolynomialModels.theoryCompositor_onSort {X : Scheme.{u}} {S T V : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    (i : Interpretation S T) (j : Interpretation T V)
    (B : LocallyFreePolynomialModels X V) (s : S.signature.SortType) :
    (((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor'.mapComp
      (ObjectProperty.homMk (Theory.ofInterpretation j) :
        (⟨T, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
          ⟨V, inferInstance, inferInstance⟩).op.toLoc
      (ObjectProperty.homMk (Theory.ofInterpretation i) :
        (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
          ⟨T, inferInstance, inferInstance⟩).op.toLoc).inv.toNatTrans.app B).onSort s =
      𝟙 (B.str.carrier (j.onSort (i.onSort s))) := by
  have fact := polynomialModeActualRowKappa_eq
    (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory)
    (⟨T, inferInstance, inferInstance⟩ : PolynomialTheory)
    (⟨V, inferInstance, inferInstance⟩ : PolynomialTheory)
    (ObjectProperty.homMk (Theory.ofInterpretation j) :
      (⟨T, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
        ⟨V, inferInstance, inferInstance⟩).op
    (ObjectProperty.homMk (Theory.ofInterpretation i) :
      (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
        ⟨T, inferInstance, inferInstance⟩).op B
  rw [fact, LocallyFreePolynomialModels.eqToHom_onSort]
  exact eqToHom_refl _ _

/-- The original whole-theory equality reads precisely the forced target-sort transport. -/
theorem LocallyFreePolynomialModels.theoryEquality_onSort {X : Scheme.{u}}
    {S T S' T' : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
    [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
    (i : Interpretation S T) (b : Interpretation T T')
    (a : Interpretation S S') (j : Interpretation S' T')
    (q : Theory.ofInterpretation i ≫ Theory.ofInterpretation b =
      Theory.ofInterpretation a ≫ Theory.ofInterpretation j)
    (B : LocallyFreePolynomialModels X T') (s : S.signature.SortType)
    (sortEq : b.onSort (i.onSort s) = j.onSort (a.onSort s)) :
    (eqToHom (congrArg
      (fun k : (⟨S, inferInstance, inferInstance⟩ : PolynomialTheory) ⟶
          ⟨T', inferInstance, inferInstance⟩ =>
        (LocallyFreePolynomialModels.PolynomialTheory.modelPullback (X := X) k).obj B)
      (ObjectProperty.hom_ext _ q.symm))).onSort s =
      eqToHom (congrArg B.str.carrier sortEq.symm) := by
  rw [LocallyFreePolynomialModels.eqToHom_onSort]


end SHIGURE.PolynomialRealizations
