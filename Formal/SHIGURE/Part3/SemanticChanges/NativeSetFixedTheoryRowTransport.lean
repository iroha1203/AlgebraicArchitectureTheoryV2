import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily

/-! # Total transport of strict Set diagram rows

The original naturality equality supplies the strong transformation.
Its total state is the component map followed by the equality transport
of the original naturality square.
-/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.StrictSetRowTransport

open CategoryTheory Opposite
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J]

/-- Promote an ordinary natural transformation to its coherent strong transformation. -/
def promote {F G : Jᵒᵖ ⥤ Cat.{u,u+1}} (a : F ⟶ G) :
    F.toPseudoFunctor' ⟶ G.toPseudoFunctor' where
  app X := a.app X.as
  naturality v := eqToIso (a.naturality v.as)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have same : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [same]
    simp
  naturality_id X := by
    simp only [Functor.toPseudoFunctor'_mapId, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp v w := by
    simp only [Functor.toPseudoFunctor'_mapComp, Strict.associator_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

variable {F G : Jᵒᵖ ⥤ Cat.{u,u+1}} (a : F ⟶ G)

/-- The actual total functor determined by the original components and naturality squares. -/
def total : TotalCategory F.toPseudoFunctor' ⥤ TotalCategory G.toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map (promote a)

/-- At the base, its original arrow is preserved exactly. -/
theorem base {A B : TotalCategory F.toPseudoFunctor'} (g : A ⟶ B) :
    ((total a).map g).base = g.base := rfl

/-- The transported original state followed by the equality transport of the original χ. -/
def stateValue {A B : TotalCategory F.toPseudoFunctor'} (g : A ⟶ B) :
    (a.app (op A.base)).toFunctor.obj A.fiber ⟶
      (G.map g.base.op).toFunctor.obj ((a.app (op B.base)).toFunctor.obj B.fiber) :=
  (a.app (op A.base)).toFunctor.map g.fiber ≫
    eqToHom (congrArg
      (fun v : F.obj (op B.base) ⟶ G.obj (op A.base) => v.toFunctor.obj B.fiber)
      (a.naturality g.base.op))

/-- The original χ expression is the actual total state. -/
theorem state {A B : TotalCategory F.toPseudoFunctor'} (g : A ⟶ B) :
    ((total a).map g).fiber = stateValue a g := by
  simp only [total, stateValue, Pseudofunctor.CoGrothendieck.map_map_fiber, promote,
    eqToIso.hom, Cat.eqToHom_app]

end SHIGURE.SemanticChanges.StrictSetRowTransport
