import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisEdge

/-! # The two polynomial comparison paths in Theorem 10.6

## Implementation notes

On each declaration piece exchange the single base map with the
chosen reduct. Compatibility with the overlap is verified at each
original sort by the two formulas for declaration transitions.
This avoids identifying the objects recovered by different lifts.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge
universe u v w t a b' c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

variable (f : T ⟶ S)

/-- The two comparisons fix the common sort even after the second
declaration restriction in Definition 10.4. -/
private theorem cut_exchange {W : DeclarationContext P} (h : V ≤ U) (g : W ≤ V)
    (A : Whole r b S U) (t : SortName W) :
    ((restriction r b T g).map (exchangeAt f h A).inv).onSort t =
      𝟙 ((Scheme.Modules.pullback f).obj
        (A.str.carrier (SheafBridge.includeSort h (SheafBridge.includeSort g t)))) :=
  (restriction_map r b g (exchangeAt f h A).inv t).trans
    (exchangeAt_inv f h A (SheafBridge.includeSort g t))

/-- After computing each factor, the square in (10.1) is an identity square. -/
private theorem id_square {C : Type v} [Category.{w} C] {X : C}
    {a b c d : X ⟶ X} (ha : a = 𝟙 X) (hb : b = 𝟙 X) (hc : c = 𝟙 X) (hd : d = 𝟙 X) :
    a ≫ b = c ≫ d := by rw [ha, hb, hc, hd]

/-- Coefficient change intertwines the global declaration comparisons on
the original total polynomial models and every structure-preserving map. -/
def baseCompareIso :
    sheafPolynomialModelPullback f ⋙ (wholeContext r b T).compare K ⋙
        ((wholeContext r b T).valid K).ι ≅
      (wholeContext r b S).compare K ⋙ ((wholeContext r b S).valid K).ι ⋙
        (baseChange r b K f).apply := by
  refine NatIso.ofComponents (fun A => Transition.isoMk
    (Pi.isoMk fun i => (exchangeAt f (K.subset i) A).symm) ?_) ?_
  · funext ⟨i,j⟩
    apply SheafPolynomialHom.ext
    funext ⟨s,hi,hj⟩
    let t : SortName (WholeContext.Presentation.intersection K (i,j)) := ⟨s,hi,hj⟩
    let l := (Inclusion.Native.meets P).left (K.piece i) (K.piece j)
    let m := (Inclusion.Native.meets P).right (K.piece i) (K.piece j)
    have h := (edge_baseChange r b K f (((wholeContext r b S).compare K).obj A).obj
      i j s hi hj).trans ((congrArg (Scheme.Modules.pullback f).map
        (edge_compare r b K A i j s hi hj)).trans ((Scheme.Modules.pullback f).map_id _))
    exact id_square (cut_exchange r b f (K.subset j) m A t) h
      (edge_compare r b K (A.pullback f) i j s hi hj)
      (cut_exchange r b f (K.subset i) l A t)
  · intro A B g
    apply Transition.hom_ext
    funext i
    exact (exchange f r b (K.subset i)).inv.naturality g

/-- On a patch the comparison of Theorem 10.6 is the inverse exchange. -/
theorem baseCompareIso_hom (A : Whole r b S U) (i : K.Index) :
    ((baseCompareIso r b K f).hom.app A).app i = (exchangeAt f (K.subset i) A).inv := rfl

end SHIGURE.PolySupport
