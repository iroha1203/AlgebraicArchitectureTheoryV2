import Formal.SHIGURE.Part3.SemanticChanges.NamedTensorFixedCoefficientAction

/-! # Scalar extension of the first rooted model comparison -/

universe u v w z a b c d

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

private theorem transport_reduct_square {C : Type u} {D : Type v} {C' : Type w} {D' : Type z}
    [Category.{a} C] [Category.{b} D] [Category.{c} C'] [Category.{d} D']
    (p : C ⥤ D) (q : C' ⥤ D') (L : C ⥤ C') (M : D ⥤ D')
    (square : p ⋙ M = L ⋙ q) {s t : D} (X : p.Fiber s) (Y : p.Fiber t)
    (h : X.val ⟶ Y.val) (e : s ⟶ t)
    (commutes : p.map h ≫ eqToHom Y.property = eqToHom X.property ≫ e) :
    q.map (L.map h) ≫ eqToHom ((transport p q L M square t).obj Y).property =
      eqToHom ((transport p q L M square s).obj X).property ≫ M.map e := by
  let X' := (transport p q L M square s).obj X
  let Y' := (transport p q L M square t).obj Y
  let hX : q.obj X'.val = M.obj (p.obj X.val) := Functor.congr_obj square.symm X.val
  let hY : q.obj Y'.val = M.obj (p.obj Y.val) := Functor.congr_obj square.symm Y.val
  have xcast : eqToHom X'.property = eqToHom hX ≫ M.map (eqToHom X.property) := by
    rw [eqToHom_map, eqToHom_trans]
  have ycast : eqToHom Y'.property = eqToHom hY ≫ M.map (eqToHom Y.property) := by
    rw [eqToHom_map, eqToHom_trans]
  have natural :
      q.map (L.map h) ≫ eqToHom hY = eqToHom hX ≫ M.map (p.map h) := by
    simpa only [eqToIso.hom, eqToHom_app, Functor.comp_map] using
      (eqToIso square.symm).hom.naturality h
  change q.map (L.map h) ≫ eqToHom Y'.property = eqToHom X'.property ≫ M.map e
  calc
    _ = (q.map (L.map h) ≫ eqToHom hY) ≫ M.map (eqToHom Y.property) := by
      rw [ycast, Category.assoc]
    _ = eqToHom hX ≫ M.map (p.map h ≫ eqToHom Y.property) := by
      rw [natural, Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [commutes, Functor.map_comp, xcast, Category.assoc]

/-- Carry a whole reduct comparison across the transport square of two native functors. -/
alias transportReductSquare := transport_reduct_square

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory.NamedDataIso

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P : Presentation k}
  {R : CommAlgCat.{u} k} (data : TensorStructure R K)

/-- Scalar extension of the actual first rebase compares the two whole
reducts by scalar extension of the actual first rooted data comparison. -/
theorem rootedCoefficient_first_reduct (names : Subsignature K P.signature)
    {S T U : Under R} (f : S ⟶ T) (g : T ⟶ U)
    (A : FixedModels names S.right (rootedData data S)) :
    let Af := (fixedCoefficientChange names f.right (rootedData data S)).obj A
    let B := rebasePoint names T.right (rootedDataMap data f) Af
    let iterated := (fixedCoefficientChange names g.right
      ((fixedDataChange f.right).obj (rootedData data S))).obj Af
    let extended := (fixedCoefficientChange names g.right (rootedData data T)).obj B.1
    (fixedReduct names U.right).map ((coefficientChange P g.right).map B.2.val.hom) ≫
        eqToHom extended.property =
      eqToHom iterated.property ≫ (fixedDataChange g.right).map (rootedDataMap data f).hom := by
  dsimp only
  let Af := (fixedCoefficientChange names f.right (rootedData data S)).obj A
  let B := rebasePoint names T.right (rootedDataMap data f) Af
  exact NativeFixedReduct.transport_reduct_square
    (fixedReduct names T.right) (fixedReduct names U.right)
    (coefficientChange P g.right) (fixedDataChange g.right)
    (fixedCoefficientSquare names g.right)
    Af B.1 B.2.val.hom (rootedDataMap data f).hom B.2.property

end SHIGURE.SemanticChanges.TensorTheory.NamedDataIso
