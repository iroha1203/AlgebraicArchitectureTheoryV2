import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport

/-! # The fixed whole realization uses the same normalized coefficient comparison -/

universe d hd j hj c hc
noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute

open CategoryTheory SemanticChanges Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section Composite

variable {D : Type d} [Category.{hd} D] {J : Type j} [Category.{hj} J]
  (G : CoefficientTheoryFamily.{d,j,hd,hj,hc,c} D J) {R S U : D}

/-- The whole coefficient compositor's inverse component is the inclusion
of the original fiber comparator. The total lift's composition comparison
is identity on the underlying fixed-theory object. -/
private theorem wholeCoefficientComposition_hom
    (f : R ⟶ S) (g : S ⟶ U) (a : TotalCategory (G.obj ⟨R⟩)) :
    ((Cat.Hom.toNatIso
      ((NativeDecoratedTransport.totalCoefficientFamily G).mapComp f.toLoc g.toLoc)).symm.app a).hom =
      (ι (G.obj ⟨U⟩) a.base).map ((G.coefficientComposition f g a.base).hom.app a.fiber) := by
  let p := map_comp_eq (G.map f.toLoc) (G.map g.toLoc)
  change (eqToHom (congrArg Functor.toCatHom p).symm).toNatTrans.app a ≫
      ((NativeDecoratedTransport.totalHomMap _ _).map (G.mapComp f.toLoc g.toLoc).inv).app a = _
  rw [Cat.eqToHom_app, eqToHom_refl, Category.id_comp]
  rfl

/-- The coefficient compositor on the whole native realization followed
by its original equality of coefficient maps. -/
def normalizedTotalCoefficientIso
    (f : R ⟶ S) (g : S ⟶ U) (h : R ⟶ U) (same : f ≫ g = h)
    (a : TotalCategory (G.obj ⟨R⟩)) :
    (NativeDecoratedTransport.totalCoefficientMap G g).obj
        ((NativeDecoratedTransport.totalCoefficientMap G f).obj a) ≅
      (NativeDecoratedTransport.totalCoefficientMap G h).obj a :=
  (Cat.Hom.toNatIso
      ((NativeDecoratedTransport.totalCoefficientFamily G).mapComp f.toLoc g.toLoc)).symm.app a ≪≫
    eqToIso (congrArg (fun j => (NativeDecoratedTransport.totalCoefficientMap G j).obj a) same)

/-- The forward component of the normalized whole comparison is the
inclusion of the native normalization in the original theory fiber. -/
theorem normalizedTotalCoefficientIso_hom_inclusion
    (f : R ⟶ S) (g : S ⟶ U) (h : R ⟶ U) (same : f ≫ g = h)
    (a : TotalCategory (G.obj ⟨R⟩)) :
    (normalizedTotalCoefficientIso G f g h same a).hom =
      (ι (G.obj ⟨U⟩) a.base).map ((G.coefficientComposition f g a.base).hom.app a.fiber ≫
        eqToHom (congrArg (fun j => (G.coefficientChange j a.base).obj a.fiber) same)) := by
  rw [normalizedTotalCoefficientIso, Iso.trans_hom, wholeCoefficientComposition_hom,
    Functor.map_comp, eqToHom_map, eqToIso.hom]

end Composite

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAbsolute
