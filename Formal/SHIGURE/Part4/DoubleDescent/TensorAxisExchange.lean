import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisEdge

/-! # The two tensor comparison paths in Theorem 10.6

## Implementation notes

On each declaration piece exchange the single base map with the
chosen reduct. Compatibility with the overlap is verified at each
original sort by the two formulas for declaration transitions.
This avoids identifying the objects recovered by different lifts.
-/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

variable (f : T ⟶ S) [Flat f]

/-- The two comparisons fix the common sort even after the second
declaration restriction in Definition 10.4. -/
private theorem cut_exchange {W : DeclarationContext P} (h : V ≤ U) (g : W ≤ V)
    (A : Whole S U) (t : SortName W) :
    ((keep g T).map ((exchange f h).inv.app A)).hom.hom.onSort (.inl t) =
      𝟙 ((Scheme.Modules.pullback f).obj
        (TensorDomains.carrier A.obj (SheafBridge.includeSort h (SheafBridge.includeSort g t)))) :=
  rfl

/-- After computing each factor, the square in (10.1) is an identity square. -/
private theorem id_square {C : Type v} [Category.{w} C] {X : C}
    {a b c d : X ⟶ X} (ha : a = 𝟙 X) (hb : b = 𝟙 X) (hc : c = 𝟙 X) (hd : d = 𝟙 X) :
    a ≫ b = c ≫ d := by rw [ha, hb, hc, hd]

/-- Coefficient change intertwines the global declaration comparisons on
the original tensor models and every structure-preserving map. -/
def baseCompareIso :
    pull (signature U) f ⋙ (retainedContext T P).compare K ⋙
        ((retainedContext T P).valid K).ι ≅
      (retainedContext S P).compare K ⋙ ((retainedContext S P).valid K).ι ⋙
        (baseChange K f).apply := by
  refine NatIso.ofComponents (fun A => Transition.isoMk
    (Pi.isoMk fun i => ((exchange f (K.subset i)).app A).symm) ?_) ?_
  · funext ⟨i,j⟩
    apply TensorAxis.hom_ext
    rintro ⟨s,hi,hj⟩
    let t : SortName (WholeContext.Presentation.intersection K (i,j)) := ⟨s,hi,hj⟩
    let l := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
    let m := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
    have h := (edge_baseChange K f (((retainedContext S P).compare K).obj A).obj
      i j s hi hj).trans ((congrArg (Scheme.Modules.pullback f).map
        (edge_compare K A i j s hi hj)).trans ((Scheme.Modules.pullback f).map_id _))
    exact id_square (cut_exchange f (K.subset j) m A t) h
      (edge_compare K ((pull (signature U) f).obj A) i j s hi hj)
      (cut_exchange f (K.subset i) l A t)
  · intro A B g
    apply Transition.hom_ext
    funext i
    exact (exchange f (K.subset i)).inv.naturality g

/-- On a patch the comparison of Theorem 10.6 is the inverse exchange. -/
theorem baseCompareIso_hom (A : Whole S U) (i : K.Index) :
    ((baseCompareIso K f).hom.app A).app i = ((exchange f (K.subset i)).app A).inv := rfl

end SHIGURE.TensorAxis
