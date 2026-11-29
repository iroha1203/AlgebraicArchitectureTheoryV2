import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleDescent
import Formal.SHIGURE.Part2.Schemes.StackAtlasGroupoid

/-! # Flat local lifts of an original flat stack test

The two genuine representations of the atlas-test fiber product are compared
by swapping its invertible comma arrow. This preserves the entire original
fiber object and both native scheme projections.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open SHIGURE.StackGeometry
attribute [local instance] uliftCategory
universe u

/-- Reversing an invertible comma arrow exchanges the two original factors. -/
private def atlasCommaSwap {A B C : Type*} [Category A] [Category B] [Category C]
    (L : A ⥤ C) (R : B ⥤ C) : IsoComma L R ⥤ IsoComma R L where
  obj z := by
    letI : IsIso z.obj.hom := z.property
    exact ⟨⟨z.obj.right,z.obj.left,inv z.obj.hom⟩,inferInstance⟩
  map {z w} p := by
    letI : IsIso z.obj.hom := z.property
    letI : IsIso w.obj.hom := w.property
    refine ObjectProperty.homMk ⟨p.hom.right,p.hom.left,?_⟩
    apply (cancel_epi z.obj.hom).1
    simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [← p.hom.w]
    simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  map_id z := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> rfl
  map_comp p q := by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext <;> rfl

/-- Reversing twice recovers the original complete comma object. -/
private def atlasCommaSwapTwice {A B C : Type*} [Category A] [Category B] [Category C]
    (L : A ⥤ C) (R : B ⥤ C) (z : IsoComma L R) :
    (atlasCommaSwap R L).obj ((atlasCommaSwap L R).obj z) ≅ z := by
  letI : IsIso z.obj.hom := z.property
  refine ObjectProperty.isoMk _ (Comma.isoMk (Iso.refl z.obj.left) (Iso.refl z.obj.right) ?_)
  change L.map (𝟙 z.obj.left) ≫ z.obj.hom =
    inv (inv z.obj.hom) ≫ R.map (𝟙 z.obj.right)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact IsIso.inv_inv.symm

/-- The inverse of an ordinary isomorphism paste reverses its factors. -/
private theorem atlasInversePaste {C : Type*} [Category C] {A A' B B' : C}
    (a : A ≅ A') (v : A' ≅ B') (b : B ≅ B') :
    b.hom ≫ v.inv ≫ a.inv = inv (a.hom ≫ v.hom ≫ b.inv) := by
  symm
  apply IsIso.inv_eq_of_hom_inv_id
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

/-- Swapping a genuine two-fiber object commutes with any scheme pullback. -/
private def atlasSwapPullback {F G H : SchemePF.{u}}
    (f : F.StrongTrans H) (g : G.StrongTrans H)
    {Y Z : Scheme.{u}} (q : Z ⟶ Y) (z : Fiber (twoFiberProduct f g) Y) :
    (atlasCommaSwap (f.app (.mk (op Z))).toFunctor (g.app (.mk (op Z))).toFunctor).obj
        (((twoFiberProduct f g).map q.op.toLoc).toFunctor.obj z) ≅
      ((twoFiberProduct g f).map q.op.toLoc).toFunctor.obj
        ((atlasCommaSwap (f.app (.mk (op Y))).toFunctor (g.app (.mk (op Y))).toFunctor).obj z) := by
  letI : IsIso z.obj.hom := z.property
  refine ObjectProperty.isoMk _ (Comma.isoMk
    (Iso.refl ((G.map q.op.toLoc).toFunctor.obj z.obj.right))
    (Iso.refl ((F.map q.op.toLoc).toFunctor.obj z.obj.left)) ?_)
  let a := (Cat.Hom.toNatIso (f.naturality q.op.toLoc)).app z.obj.left
  let b := (Cat.Hom.toNatIso (g.naturality q.op.toLoc)).app z.obj.right
  let v := (H.map q.op.toLoc).toFunctor.mapIso (asIso z.obj.hom)
  change (g.app (.mk (op Z))).toFunctor.map
      (𝟙 ((G.map q.op.toLoc).toFunctor.obj z.obj.right)) ≫ (b.hom ≫ v.inv ≫ a.inv) =
    inv (a.hom ≫ v.hom ≫ b.inv) ≫ (f.app (.mk (op Z))).toFunctor.map
      (𝟙 ((F.map q.op.toLoc).toFunctor.obj z.obj.left))
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (atlasInversePaste a v b).trans
    (Category.comp_id (inv (a.hom ≫ v.hom ≫ b.inv))).symm

/-- The classifier of a swapped universal object in each represented fiber. -/
private def atlasSwapClassify {F : SchemePF.{u}} {X T : Scheme.{u}}
    (x : Fiber F X) (t : Fiber F T)
    (r : SchemeRepresentationOver (twoFiberProduct (schemePoint F x) (schemePoint F t))
      (twoFiberProjection₂ (schemePoint F x) (schemePoint F t)))
    (s : SchemeRepresentationOver (twoFiberProduct (schemePoint F t) (schemePoint F x))
      (twoFiberProjection₂ (schemePoint F t) (schemePoint F x))) : r.total ⟶ s.total :=
  s.classify ((atlasCommaSwap ((schemePoint F x).app (.mk (op r.total))).toFunctor
    ((schemePoint F t).app (.mk (op r.total))).toFunctor).obj r.universal)

/-- The actual swapped classifier preserves the other original projection. -/
private theorem atlasSwapClassify_projection {F : SchemePF.{u}} {X T : Scheme.{u}}
    (x : Fiber F X) (t : Fiber F T)
    (r : SchemeRepresentationOver (twoFiberProduct (schemePoint F x) (schemePoint F t))
      (twoFiberProjection₂ (schemePoint F x) (schemePoint F t)))
    (s : SchemeRepresentationOver (twoFiberProduct (schemePoint F t) (schemePoint F x))
      (twoFiberProjection₂ (schemePoint F t) (schemePoint F x))) :
    atlasSwapClassify x t r s ≫ s.projection = r.universal.obj.left.down.as :=
  s.classify_projection ((atlasCommaSwap ((schemePoint F x).app (.mk (op r.total))).toFunctor
    ((schemePoint F t).app (.mk (op r.total))).toFunctor).obj r.universal)

/-- The two actual swapped classifying maps are inverse, by representation counits. -/
private theorem atlasSwapClassify_comp {F : SchemePF.{u}} {X T : Scheme.{u}}
    (x : Fiber F X) (t : Fiber F T)
    (r : SchemeRepresentationOver (twoFiberProduct (schemePoint F x) (schemePoint F t))
      (twoFiberProjection₂ (schemePoint F x) (schemePoint F t)))
    (s : SchemeRepresentationOver (twoFiberProduct (schemePoint F t) (schemePoint F x))
      (twoFiberProjection₂ (schemePoint F t) (schemePoint F x))) :
    atlasSwapClassify x t r s ≫ atlasSwapClassify t x s r = 𝟙 r.total := by
  let z := (atlasCommaSwap ((schemePoint F x).app (.mk (op r.total))).toFunctor
    ((schemePoint F t).app (.mk (op r.total))).toFunctor).obj r.universal
  let w := (atlasCommaSwap ((schemePoint F t).app (.mk (op s.total))).toFunctor
    ((schemePoint F x).app (.mk (op s.total))).toFunctor).obj s.universal
  let q := atlasSwapClassify x t r s
  have h := r.classify_eq_of_iso
    ((atlasSwapPullback (schemePoint F t) (schemePoint F x) q s.universal).symm ≪≫
      (atlasCommaSwap ((schemePoint F t).app (.mk (op r.total))).toFunctor
        ((schemePoint F x).app (.mk (op r.total))).toFunctor).mapIso (s.universalPullbackIso z) ≪≫
      atlasCommaSwapTwice ((schemePoint F x).app (.mk (op r.total))).toFunctor
        ((schemePoint F t).app (.mk (op r.total))).toFunctor r.universal)
  exact (r.classify_pullback q w).symm.trans (h.trans r.classify_universal)

/-- Native schemes representing the two orders of the original fiber product
are genuinely isomorphic, without replacing any test fiber. -/
private def atlasSwapRepresentationIso {F : SchemePF.{u}} {X T : Scheme.{u}}
    (x : Fiber F X) (t : Fiber F T)
    (r : SchemeRepresentationOver (twoFiberProduct (schemePoint F x) (schemePoint F t))
      (twoFiberProjection₂ (schemePoint F x) (schemePoint F t)))
    (s : SchemeRepresentationOver (twoFiberProduct (schemePoint F t) (schemePoint F x))
      (twoFiberProjection₂ (schemePoint F t) (schemePoint F x))) : r.total ≅ s.total where
  hom := atlasSwapClassify x t r s
  inv := atlasSwapClassify t x s r
  hom_inv_id := atlasSwapClassify_comp x t r s
  inv_hom_id := atlasSwapClassify_comp t x s r

/-- A flat original stack test admits genuine atlas lifts whose legs to
the atlas are all flat. This asserts existence of good lifts, and makes
no flatness claim about the independently chosen default lifts. -/
theorem stackAtlasFlatLocalLifts_nonempty (F : SchemePF.{u})
    {X : Scheme.{u}} (x : Fiber F X)
    (atlas : SchemeMorphProperty (schemePoint F x)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f ∧ Surjective f))
    {T : Scheme.{u}} (t : Fiber F T)
    (flat : SchemeMorphProperty (schemePoint F t)
      (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f)) :
    ∃ L : StackAtlasLocalLifts F x (⟨T,t⟩ : CoGrothendieck F), ∀ i, Flat (L.leg i) := by
  obtain ⟨r,hr⟩ := atlas T t
  obtain ⟨s,hs⟩ := flat X x
  let e := atlasSwapRepresentationIso x t r s
  let a : s.total ⟶ T := s.universal.obj.left.down.as
  have hmap : e.inv ≫ r.projection = a := atlasSwapClassify_projection t x s r
  letI : Flat r.projection := hr.1
  letI : LocallyOfFinitePresentation r.projection := hr.2.1
  letI : Surjective r.projection := hr.2.2
  letI : IsIso e.inv := inferInstance
  letI : Flat a := by rw [← hmap]; infer_instance
  letI : LocallyOfFinitePresentation a := by rw [← hmap]; infer_instance
  letI : Surjective a := by rw [← hmap]; infer_instance
  let cover : FppfCover.{u,u} T := Precoverage.ZeroHypercover.singleton a
    ((Scheme.singleton_mem_precoverage_iff FppfComponent a).2
      ⟨a.surjective,⟨inferInstance,inferInstance⟩⟩)
  let z := s.universal
  have hp : z.obj.right.down.as = s.projection := s.universal_projection
  letI : IsIso z.obj.hom := z.property
  have he : ((schemePoint F x).app (.mk (op s.total))).toFunctor.obj z.obj.right =
      (F.map s.projection.op.toLoc).toFunctor.obj x := by
    change (F.map z.obj.right.down.as.op.toLoc).toFunctor.obj x = _
    rw [hp]
  let β : (F.map a.op.toLoc).toFunctor.obj t ≅
      (F.map s.projection.op.toLoc).toFunctor.obj x := asIso z.obj.hom ≪≫ eqToIso he
  refine ⟨⟨cover,fun _ => s.projection,fun _ => β.symm⟩,?_⟩
  intro i
  exact hs.1

end SHIGURE.SchemeDescent
