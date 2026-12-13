import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedTensorTotalConsumers

/-! # Ordinary arrows of an original strict theory row -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- For the strict theory rows of Setup 7.1, identify strong transformations from equal components
and heterogeneously equal naturality cells. -/
private theorem strongData_eq {I : Type*} [Category I] {F G : I ⥤ Cat}
    (α β : F.toPseudoFunctor' ⟶ G.toPseudoFunctor') (apps : α.app = β.app)
    (cells : ∀ {X Y : LocallyDiscrete I} (f : X ⟶ Y),
      HEq (α.naturality f) (β.naturality f)) : α = β := by
  cases α with
  | mk a n hn hi hc =>
    cases β with
    | mk a' n' hn' hi' hc' =>
      dsimp only at apps cells
      cases apps
      have naturalities : @n = @n' := by
        funext X Y f
        exact eq_of_heq (cells f)
      cases naturalities
      rfl

/-- Turn equality of Cat arrows into the same comparison before and after passing to functors, as
needed for ordinary theory rows in Setup 7.1. -/
private theorem ordinaryCellIso {C D : Cat} {F G : C ⟶ D} (p : F = G) :
    Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor p)) = eqToIso p :=
  (congrArg Cat.Hom.isoMk (TheoryRows.natIso_transport p).symm).trans (Cat.Hom.isoMk_toNatIso _)


/-- The ordinary natural transformation underlying a strict row change uses its original squares. -/
def ordinaryTheoryRows {B I : Type*} [Category B] [Category I] (D : TheoryRows B I)
    {R S : B} (e : R ⟶ S) : D.row R ⟶ D.row S where
  app i := (D.coeff i).map e.toLoc
  naturality {_ _} f := D.square e f

/-- Promotion of the ordinary row yields the original strong row change. -/
theorem ordinaryTheoryRows_strong {B I : Type*} [Category B] [Category I] (D : TheoryRows B I)
    {R S : B} (e : R ⟶ S) : ordinaryChange (ordinaryTheoryRows D e) = D.change e := by
  apply strongData_eq (ordinaryChange (ordinaryTheoryRows D e)) (D.change e) rfl
  intro X Y f
  apply heq_of_eq
  change Cat.Hom.isoMk (eqToIso (congrArg Cat.Hom.toFunctor (D.square e f.as))) =
    eqToIso (D.square e f.as)
  exact ordinaryCellIso (D.square e f.as)

/-- At any original object, the row cell is the same original native equality transport. -/
theorem ordinaryTheoryRows_point {B I : Type*} [Category B] [Category I] (D : TheoryRows B I)
    {R S : B} (e : R ⟶ S) {X Y : I} (f : X ⟶ Y) (Z : (D.row R).obj X) :
    eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (D.square e f)) Z) =
      (Cat.Hom.toNatIso ((D.change e).naturality f.toLoc)).hom.app Z := by
  change eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (D.square e f)) Z) =
    (eqToHom (D.square e f)).toNatTrans.app Z
  exact (Cat.eqToHom_app _ _ (D.square e f) Z).symm

end SHIGURE.SemanticChanges.NativeFixedReduct
