import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeTransportFamily
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveIndexedTransport

/-! Referenced rows over a diagram of actual retained-theory inclusions. -/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe bu bv iu iv cu cv j jh

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII
namespace ReferenceSection

variable {B : Type bu} [Category.{bv} B] {I : Type iu} [Category.{iv} I]
variable {D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I} {r : I}
variable {J : Type j} [Category.{jh} J]
variable (M : ReferenceSection (r := r) D)
variable (F : Jᵒᵖ ⥤ I) (i : F ⟶ (Functor.const Jᵒᵖ).obj r)

/-- The native pullbacks underlying this restriction of the original theory
rows. The inclusion triangle is exactly naturality of the theory inclusions. -/
def nativeRows (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I) (b : B) : NativeTheoryPullbacks J ((D.coeff r).obj (.mk b)) where
  fiber a := (D.coeff (F.obj (.op a))).obj (.mk b)
  pull f := (D.pull b (F.map f.op)).toFunctor
  pull_id a := by
    exact congrArg Cat.Hom.toFunctor ((congrArg (D.pull b) (F.map_id (.op a))).trans (D.pull_id b _))
  pull_comp f g := by
    exact congrArg Cat.Hom.toFunctor ((D.pull_comp b (F.map g.op) (F.map f.op)).symm.trans
      (congrArg (D.pull b) (F.map_comp g.op f.op).symm))
  reduct a := (D.pull b (i.app (.op a))).toFunctor
  triangle f := by
    have e := (i.naturality f.op).trans (Category.comp_id _)
    exact congrArg Cat.Hom.toFunctor ((D.pull_comp b _ _).symm.trans (congrArg (D.pull b) e))

/-- The original base-change square, now operating on whole-reference maps. -/
def nativeChange (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I) {b c : B} (f : b ⟶ c) :
    NativeTheoryPullbacks.ModelTransport (nativeRows F i D b) (nativeRows F i D c) where
  fixed := ((D.coeff r).map f.toLoc).toFunctor
  model a := ((D.coeff (F.obj (.op a))).map f.toLoc).toFunctor
  reductSquare a := congrArg Cat.Hom.toFunctor (D.square f (i.app (.op a))).symm
  pullSquare h := congrArg Cat.Hom.toFunctor (D.square f (F.map h.op))

variable (hu : ∀ b, D.UnitNatural b)
variable (hc : ∀ {b c e : B} (f : b ⟶ c) (g : c ⟶ e), D.CompNatural f g)

/-- Assemble the referenced coefficient pseudofunctors and the strict model
pullback in a particular allowed theory diagram. -/
def rows : TheoryRows B Jᵒᵖ where
  coeff a := M.coefficient hu hc (i.app a)
  pull b {_x _y} a := ((nativeRows F i D b).refPull (M.value b) a.unop).toCatHom
  pull_id b a := ((nativeRows F i D b).theoryFunctor (M.value b)).map_id a
  pull_comp b {_x _y _z} f g := ((nativeRows F i D b).theoryFunctor (M.value b)).map_comp f g
  square {_b _c} f {_x _y} h :=
    congrArg Functor.toCatHom ((nativeChange F i D f).square (M.image f) h.unop)

private theorem row_pull_endpoint (b : B) {x y : Jᵒᵖ} (h : x ⟶ y)
    (A : M.Model (b := b) (i.app x)) :
    (((nativeRows F i D b).refPull (M.value b) h.unop).obj A).endpoint =
      (D.pull b (F.map h)).toFunctor.obj A.endpoint := rfl

/-- The referenced unit rectangle is detected on underlying model maps,
where it is the existing unit rectangle at the same theory arrow. -/
theorem rowsUnit (b : B) : (M.rows F i hu hc).UnitNatural b := by
  intro x y f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext A
  apply Subtype.ext
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app]
  let P := ((nativeRows F i D b).refPull (M.value b) f.unop)
  let sq := (M.rows F i hu hc).square (𝟙 b) f
  let evaluate : (Cat.of (M.Model (b := b) (i.app x)) ⟶
      Cat.of (M.Model (b := b) (i.app y))) → M.Model (b := b) (i.app y) :=
    fun H => H.toFunctor.obj A
  let transport := congrArg evaluate sq
  change ((M.unitIso hu b (i.app y)).hom.app (P.obj A)).val ≫
    𝟙 (P.obj A).endpoint =
    (eqToHom transport).val ≫
      (D.pull b (F.map f)).toFunctor.map (((M.unitIso hu b (i.app x)).hom.app A).val)
  rw [ReferenceSection.unitIso_hom_val M hu b (i.app y) (P.obj A)]
  refine (Category.comp_id _).trans ?_
  have e := congrArg (fun k => k.toNatTrans.app A.endpoint) (hu b (F.map f))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app] at e
  simpa only [reference_eqToHom_val, eqToHom_refl, Category.comp_id, row_pull_endpoint,
    ReferenceSection.unitIso_hom_val] using e

/-- The referenced composition rectangle is the existing rectangle on
underlying model maps. Equality transports use the same original functors. -/
theorem rowsComp {b c e : B} (f : b ⟶ c) (g : c ⟶ e) :
    (M.rows F i hu hc).CompNatural f g := by
  intro x y h
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext A
  apply Subtype.ext
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app]
  let P := ((nativeRows F i D b).refPull (M.value b) h.unop)
  let sq := (M.rows F i hu hc).square (f ≫ g) h
  let sqComp := (M.rows F i hu hc).comp_square f g h
  let evaluate : (Cat.of (M.Model (b := b) (i.app x)) ⟶
      Cat.of (M.Model (b := e) (i.app y))) → M.Model (b := e) (i.app y) :=
    fun H => H.toFunctor.obj A
  let transport := congrArg evaluate sq
  let transportComp := congrArg evaluate sqComp
  change ((M.compIso hc f g (i.app y)).hom.app (P.obj A)).val ≫
    (eqToHom transportComp).val =
    (eqToHom transport).val ≫
      (D.pull e (F.map h)).toFunctor.map (((M.compIso hc f g (i.app x)).hom.app A).val)
  have cell := congrArg (fun k => k.toNatTrans.app A.endpoint) (hc f g (F.map h))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app] at cell
  simpa only [reference_eqToHom_val, row_pull_endpoint,
    ReferenceSection.compIso_hom_val] using cell

/-- The coherent family on the actual referenced Part II model categories. -/
def family : CoefficientTheoryFamily B J :=
  (M.rows F i hu hc).assemble (M.rowsUnit F i hu hc) (M.rowsComp F i hu hc)

/-- Each arrow of the assembled family uses the actual referenced model
map and the original equality square, including in the total category. -/
theorem family_map {b c : B} (f : b ⟶ c) :
    (M.family F i hu hc).map f.toLoc = (nativeChange F i D f).strong (M.image f) := by
  rfl

/-- Read all comparisons using the existing primitive symbols at each
coefficient or context, with the generated family acting on their maps. -/
def evaluation (mode : ∀ b : B, PrimitiveTheoryMode ((nativeRows F i D b).semantics (M.value b))) :=
  (M.family F i hu hc).primitiveEvaluation mode

end ReferenceSection
end SHIGURE.SemanticChanges.OriginalPartII
