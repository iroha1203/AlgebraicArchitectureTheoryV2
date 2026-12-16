import Formal.SHIGURE.Part4.DoubleDescent.SheafCoverData

/-!
# The canonical change of chart on the relative site

## Implementation notes

Reducing an equality of two iterated restrictions inside each projection is
expensive. We characterize the induced identification by its action on
sections (`transport_exists`). The section types have different test indices,
so we use heterogeneous equality until the test indices are identified.
The lemma `composite` computes the resulting map without unfolding any
structure predicates.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section
namespace SHIGURE.SheafCover
open Copying

variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {sig : Signature.{u}}

/-- The two restrictions through a fiber product have the same base map. -/
theorem chart_eq (A : Fiber sig S) (i j : C.I₀) :
    restrictStructure (pullback.fst (C.f i) (C.f j)) (restrictStructure (C.f i) A) =
      restrictStructure (pullback.snd (C.f i) (C.f j)) (restrictStructure (C.f j) A) := by
  rw [restrictStructure_comp, restrictStructure_comp, pullback.condition]

/-- Equal structures admit an identification acting by transport on every test. -/
private theorem transport_exists {V : Scheme.{u}} {A B : Fiber sig V} (e : A = B) :
    ∃ t : A ≅ B, ∀ (s : sig.SortType) (U : Over V) (x : (A.carrier s).val.obj (op U)),
      HEq ((t.hom.onSort s).val.app (op U) x) x := by
  subst B
  exact ⟨Iso.refl _, fun _ _ _ => HEq.rfl⟩

/-- The charts with the canonical comparison of iterated restrictions. -/
def charts (A : Fiber sig S) : StructureCharts C sig where
  chart i := restrictStructure (C.f i) A
  transition i j := (transport_exists (chart_eq C A i j)).choose

/-- On equal tests the transported section agrees with restriction. -/
private theorem cast_section {U V : Over S} (e : V = U) (X : ZariskiSheaf S)
    {x : X.val.obj (op U)} {y : X.val.obj (op V)} (h : HEq y x) :
    y = X.val.map (eqToHom e).op x := by
  subst V
  change y = X.val.map (𝟙 U).op x
  rw [op_id, FunctorToTypes.map_id_apply]
  exact eq_of_heq h

/-- Compute the composite on an arbitrary sheaf, independently of the structure. -/
private theorem composite {U V W Y T : Over S} (X : ZariskiSheaf S)
    (a : W ⟶ T) (b : Y ⟶ T) (l : U ⟶ W) (r : Y ⟶ V) (e : V = U)
    (h : r ≫ eqToHom e ≫ l ≫ a = b) (x : X.val.obj (op T))
    (y : X.val.obj (op V)) (w : HEq y (X.val.map l.op (X.val.map a.op x))) :
    X.val.map r.op y = X.val.map b.op x := by
  rw [cast_section e X w, ← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply,
    ← FunctorToTypes.map_comp_apply, ← op_comp, ← op_comp, ← op_comp]
  simp only [Category.assoc, h]

/-- Identifying tests on the overlap agrees with identifying them over the base. -/
theorem charts_apply (A : Fiber sig S) (s : sig.SortType)
    {i j : C.I₀} {T : Over S} (a : CoverLift C i T) (b : CoverLift C j T)
    (x : (A.carrier s).val.obj (op T)) :
    ((charts C A).carrierCharts s).transitionAt a b ((A.carrier s).val.map a.toBase.hom.op x) =
      (A.carrier s).val.map b.toBase.hom.op x := by
  let p := pullback.fst (C.f i) (C.f j)
  let q := pullback.snd (C.f i) (C.f j)
  let U := a.overlapTest b
  let L := (Over.map (C.f i)).obj ((Over.map p).obj U)
  let R := (Over.map (C.f j)).obj ((Over.map q).obj U)
  have e : R = L := by
    exact congrArg (fun K : Over (pullback (C.f i) (C.f j)) ⥤ Over S => K.obj U)
      (show Over.map q ⋙ Over.map (C.f j) = Over.map p ⋙ Over.map (C.f i) by
        dsimp only [p, q]
        rw [← Over.mapComp_eq, ← Over.mapComp_eq, pullback.condition])
  let l := (Over.map (C.f i)).map (a.overlapLeft b).hom
  let r := (Over.map (C.f j)).map (a.overlapRight b).inv
  let t := eqToHom e
  have ht : t.left = 𝟙 T.left := by
    unfold t
    rw [Over.eqToHom_left]
    rfl
  have h : r ≫ t ≫ l ≫ a.toBase.hom = b.toBase.hom := by
    apply Over.OverMorphism.ext
    change 𝟙 T.left ≫ t.left ≫ 𝟙 T.left ≫ 𝟙 T.left = 𝟙 T.left
    rw [ht, Category.id_comp, Category.id_comp]
    exact Category.id_comp _
  let X := A.carrier s
  let z := X.val.map l.op (X.val.map a.toBase.hom.op x)
  exact composite X a.toBase.hom b.toBase.hom l r e h x
    ((((charts C A).transition i j).hom.onSort s).val.app (op U) z)
    ((transport_exists (chart_eq C A i j)).choose_spec s U z)

end SHIGURE.SheafCover
