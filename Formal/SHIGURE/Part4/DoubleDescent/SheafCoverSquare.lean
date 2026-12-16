import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverData

/-! # Recovering the descent square from common lifted tests -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} {C : Scheme.OpenCover.{u} S} {sig : Signature.{u}}

/-- Every test over a double intersection is recovered from its two chart projections. -/
private theorem overlap_ext (i j : C.I₀) {F G : ZariskiSheaf (CoverOverlap C i j)}
    {f g : F ⟶ G}
    (h : ∀ {T : Over S} (a : CoverLift C i T) (b : CoverLift C j T)
      (x : F.val.obj (op (a.overlapTest b))),
      f.val.app (op (a.overlapTest b)) x = g.val.app (op (a.overlapTest b)) x) :
    f = g := by
  ext V x
  let p := pullback.fst (C.f i) (C.f j)
  let q := pullback.snd (C.f i) (C.f j)
  let T := Over.mk ((V.unop.hom ≫ p) ≫ C.f i)
  let a : CoverLift C i T := ⟨V.unop.hom ≫ p, rfl⟩
  let b : CoverLift C j T := ⟨V.unop.hom ≫ q, by
    change (V.unop.hom ≫ q) ≫ C.f j = (V.unop.hom ≫ p) ≫ C.f i
    rw [Category.assoc, Category.assoc, show p ≫ C.f i = q ≫ C.f j from pullback.condition]⟩
  have e : (a.overlapTest b).hom = V.unop.hom := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have eq : a.overlapTest b = V.unop :=
    congrArg (fun k : V.unop.left ⟶ CoverOverlap C i j => Over.mk k) e
  have w := h a b
  rw [eq] at w
  exact w x

/-- Cancel the two projection isomorphisms in a square of sections on common lifts. -/
private theorem chart_square {D E : SheafCharts C} (f : D.Arrow E) (i j : C.I₀) :
    (Scheme.zariskiTopology.overMapPullback (Type u) (pullback.fst (C.f i) (C.f j))).map
        (f.onChart i) ≫ (E.transition i j).hom =
      (D.transition i j).hom ≫
        (Scheme.zariskiTopology.overMapPullback (Type u) (pullback.snd (C.f i) (C.f j))).map
          (f.onChart j) := by
  apply overlap_ext (C := C) i j
  intro T a b x
  obtain ⟨y, rfl⟩ := ((D.chart i).val.mapIso (a.overlapLeft b).op).toEquiv.surjective x
  apply ((E.chart j).val.mapIso (a.overlapRight b).symm.op).toEquiv.injective
  have w := f.commute a b y
  unfold SheafCharts.transitionAt at w
  rw [← FunctorToTypes.naturality _ _ (f.onChart i).val,
    FunctorToTypes.naturality _ _ (f.onChart j).val] at w
  exact w

/-- Construct a descent morphism from local structure maps commuting on all lifted tests. -/
def ofTests {A B : Data C sig} (f : ∀ i, A.chart i ⟶ B.chart i)
    (h : ∀ (s : sig.SortType) {i j : C.I₀} {T : Over S}
      (a : CoverLift C i T) (b : CoverLift C j T)
      (x : ((A.chart i).carrier s).val.obj (op a.test)),
      (B.carrierCharts s).transitionAt a b (((f i).onSort s).val.app (op a.test) x) =
        ((f j).onSort s).val.app (op b.test) ((A.carrierCharts s).transitionAt a b x)) :
    A ⟶ B :=
  ⟨f, by
    intro i j
    apply SheafStructure.Hom.ext
    funext s
    let g : (A.carrierCharts s).Arrow (B.carrierCharts s) :=
      ⟨fun k => (f k).onSort s, fun a b x => h s a b x⟩
    exact chart_square g i j⟩

end SHIGURE.SheafCover
