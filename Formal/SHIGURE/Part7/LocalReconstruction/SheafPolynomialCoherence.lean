import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialPullbacks

/-! # Coherence of coefficient change on the recovered sheaf categories

## Implementation notes

The unit and composition components already have explicit values on
the linear maps. As for the coefficient pseudofunctor of Part 3,
these jointly faithful components reduce the three coherence equations
to the corresponding ones for pullback of module sheaves. The universe of
local Hom includes the universe of test schemes.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.ModelTable

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations

noncomputable section

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- The unit transformation on tables has the module unit on each carrier. -/
theorem pullbackId_hom_onSort (A : ModelTable X T) (s) :
    onSort ((pullbackId X).hom.app A) s =
      (Scheme.Modules.pullbackId X).hom.app (A.data.carrier s) :=
  pullbackIdIso_hom_onSort A s

/-- The unit transformation on tables has the inverse module unit on each carrier. -/
theorem pullbackId_inv_onSort (A : ModelTable X T) (s) :
    onSort ((pullbackId X).inv.app A) s =
      (Scheme.Modules.pullbackId X).inv.app (A.data.carrier s) :=
  pullbackIdIso_inv_onSort A s

/-- The composition transformation on tables reads the forward module comparison. -/
theorem pullbackComp_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y) (A : ModelTable X T) (s) :
    onSort ((pullbackComp f g).hom.app A) s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.data.carrier s) :=
  pullbackCompIso_hom_onSort f g A s

/-- The inverse composition transformation reads the inverse module comparison. -/
theorem pullbackComp_inv_onSort (f : Y ⟶ X) (g : Z ⟶ Y) (A : ModelTable X T) (s) :
    onSort ((pullbackComp f g).inv.app A) s =
      (Scheme.Modules.pullbackComp g f).inv.app (A.data.carrier s) :=
  pullbackCompIso_inv_onSort f g A s

section Equations

variable {W : Scheme.{u}}

/-- The two ways to compose three pullbacks agree on each original model table. -/
private theorem associativity (f : X ⟶ W) (g : Y ⟶ X) (h : Z ⟶ Y)
    (A : ModelTable W T) :
    (pullbackComp (g ≫ f) h).inv.app A ≫
        (pullback T h).map ((pullbackComp f g).inv.app A) ≫
        (pullbackComp g h).hom.app ((pullback T f).obj A) ≫
        (pullbackComp f (h ≫ g)).hom.app A =
      𝟙 ((pullback T (h ≫ g ≫ f)).obj A) := by
  apply onSort_ext
  intro s
  have law := congrArg (fun η => η.app (A.data.carrier s))
    (Scheme.Modules.pseudofunctor_associativity h g f)
  rw [comp_onSort, comp_onSort, comp_onSort, id_onSort, pullback_onSort,
    pullbackComp_inv_onSort, pullbackComp_inv_onSort,
    pullbackComp_hom_onSort, pullbackComp_hom_onSort]
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, eqToHom_app, eqToHom_refl, NatTrans.id_app,
    Category.id_comp] using law

/-- The first pullback unit is the identity on every table. -/
private theorem left_unit (f : Y ⟶ X) (A : ModelTable X T) :
    (pullbackComp (𝟙 X) f).inv.app A ≫ (pullback T f).map ((pullbackId X).hom.app A) =
      𝟙 ((pullback T (f ≫ 𝟙 X)).obj A) := by
  apply onSort_ext
  intro s
  have law := congrArg (fun η => η.app (A.data.carrier s))
    (Scheme.Modules.pseudofunctor_left_unitality f)
  rw [comp_onSort, id_onSort, pullback_onSort, pullbackComp_inv_onSort, pullbackId_hom_onSort]
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app, eqToHom_refl, NatTrans.id_app, Category.comp_id] using law

/-- The second pullback unit is the identity on every table. -/
private theorem right_unit (f : Y ⟶ X) (A : ModelTable X T) :
    (pullbackComp f (𝟙 Y)).inv.app A ≫ (pullbackId Y).hom.app ((pullback T f).obj A) =
      𝟙 ((pullback T (𝟙 Y ≫ f)).obj A) := by
  apply onSort_ext
  intro s
  have law := congrArg (fun η => η.app (A.data.carrier s))
    (Scheme.Modules.pseudofunctor_right_unitality f)
  rw [comp_onSort, id_onSort, pullbackComp_inv_onSort, pullbackId_hom_onSort]
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app, eqToHom_refl, NatTrans.id_app, Category.comp_id] using law

end Equations

/-- Theorem 22.2a(3). Scheme changes, their unit, their composition and
all diagrams for iterated changes form an actual pseudofunctor of local tables. -/
def coefficientPseudofunctor (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u+1,u+1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (ModelTable X.unop T))
    (fun f => (pullback T f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (pullbackId (T := T) X.unop))
    (fun f g => Cat.Hom.isoMk (pullbackComp (T := T) f.unop g.unop).symm)
    ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.eqToHom_app]
    simp only [Functor.toCatHom_toFunctor, eqToHom_refl, Category.id_comp]
    exact associativity f.unop g.unop h.unop A
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.eqToHom_app]
    simp only [Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
    exact left_unit f.unop A
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.eqToHom_app]
    simp only [Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
    exact right_unit f.unop A

end

end SHIGURE.Reconstruction.SheafPolynomial.ModelTable
