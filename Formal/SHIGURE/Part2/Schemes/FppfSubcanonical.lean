import Formal.SHIGURE.Part2.Schemes.FppfBaseMaps
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-! # Subcanonicity of the fppf site of schemes

The local maps first descend on the inverse images of affine open charts
of their target. Universal openness descends these inverse images to open
subsets of the base. The affine-target descent theorem constructs their
scheme morphisms, and Zariski gluing constructs the global morphism.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

section OpenDescent

variable {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (m : ∀ i, cover.X i ⟶ Y)
  (compatible : Presieve.Arrows.Compatible (yoneda.obj Y) cover.f m)

/-- The open image on the base of a compatible family of inverse images.
This is the open-set construction used to localize scheme-map descent. -/
def descendedTargetOpen (V : Y.Opens) : X.Opens :=
  ⟨⋃ i, cover.f i '' ((m i) ⁻¹' (V : Set Y)), by
    apply isOpen_iUnion
    intro i
    letI : Flat (cover.f i) := (cover.map_prop i).1
    letI : LocallyOfFinitePresentation (cover.f i) := (cover.map_prop i).2
    exact (cover.f i).isOpenMap _ (V.isOpen.preimage (m i).continuous)⟩

include compatible in
/-- Compatibility on the actual fiber products makes the descended open
have exactly the prescribed inverse image on every original component. -/
theorem mem_descendedTargetOpen_iff (V : Y.Opens) (i : cover.I₀) (x : cover.X i) :
    cover.f i x ∈ descendedTargetOpen cover m V ↔ m i x ∈ V := by
  constructor
  · intro hx
    obtain ⟨j, y, hy, hxy⟩ := Set.mem_iUnion.mp hx
    obtain ⟨z, hzi, hzj⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy.symm
    have eq : pullback.fst (cover.f i) (cover.f j) ≫ m i =
        pullback.snd (cover.f i) (cover.f j) ≫ m j :=
      compatible i j _ _ _ pullback.condition
    have value := congrArg (fun f : pullback (cover.f i) (cover.f j) ⟶ Y => f z) eq
    simp only [Scheme.Hom.comp_apply, hzi, hzj] at value
    exact value.symm ▸ hy
  · intro hx
    exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩

end OpenDescent

section LocalMaps

variable {X Y : Scheme.{u}} {cover : FppfCover.{u,v} X}
  (m : ∀ i, cover.X i ⟶ Y)

/-- Recovery on a pulled-back cover is also recovery on each test object
mapping compatibly to its base and one original cover component. -/
private theorem recovered_on_test {U : Scheme.{u}} (a : U ⟶ X) (g : U ⟶ Y)
    (h : ∀ i, (cover.pullback₁ a).f i ≫ g = cover.pullbackHom a i ≫ m i)
    {T : Scheme.{u}} {i : cover.I₀} (p : T ⟶ U) (q : T ⟶ cover.X i)
    (w : p ≫ a = q ≫ cover.f i) : p ≫ g = q ≫ m i := by
  let k := pullback.lift p q w
  have left : k ≫ (cover.pullback₁ a).f i = p := pullback.lift_fst p q w
  have right : k ≫ cover.pullbackHom a i = q := pullback.lift_snd p q w
  calc
    p ≫ g = k ≫ (cover.pullback₁ a).f i ≫ g := by rw [← Category.assoc, left]
    _ = k ≫ cover.pullbackHom a i ≫ m i := congrArg (k ≫ ·) (h i)
    _ = q ≫ m i := by rw [← Category.assoc, right]

/-- Morphisms recovered from the same local family agree on their overlap. -/
private theorem recovered_agree {U V T : Scheme.{u}} {a : U ⟶ X} {b : V ⟶ X}
    {g : U ⟶ Y} {h : V ⟶ Y}
    (hg : ∀ i, (cover.pullback₁ a).f i ≫ g = cover.pullbackHom a i ≫ m i)
    (hh : ∀ i, (cover.pullback₁ b).f i ≫ h = cover.pullbackHom b i ≫ m i)
    (p : T ⟶ U) (q : T ⟶ V) (w : p ≫ a = q ≫ b) : p ≫ g = q ≫ h := by
  let W := cover.pullback₁ (p ≫ a)
  apply fppfCover_hom_ext W
  intro i
  let r := W.f i
  let s := cover.pullbackHom (p ≫ a) i
  have eq : s ≫ cover.f i = r ≫ p ≫ a := cover.pullbackHom_map (p ≫ a) i
  have ep : (r ≫ p) ≫ a = s ≫ cover.f i := by rw [Category.assoc, ← eq]
  have eq' : (r ≫ q) ≫ b = s ≫ cover.f i := by rw [Category.assoc, ← w, ← eq]
  change r ≫ p ≫ g = r ≫ q ≫ h
  rw [← Category.assoc, ← Category.assoc]
  exact (recovered_on_test m a g hg (r ≫ p) s ep).trans
    (recovered_on_test m b h hh (r ≫ q) s eq').symm

/-- Recovered maps on an open cover glue to a global map recovering the
original family. This API lemma supports arbitrary-target fppf descent. -/
private theorem recovered_glue (opens : Scheme.OpenCover.{w} X)
    (g : ∀ a, opens.X a ⟶ Y)
    (hg : ∀ a i, (cover.pullback₁ (opens.f a)).f i ≫ g a =
      cover.pullbackHom (opens.f a) i ≫ m i) :
    ∃! f : X ⟶ Y, ∀ i, cover.f i ≫ f = m i := by
  have equal (a b : opens.I₀) : pullback.fst (opens.f a) (opens.f b) ≫ g a =
      pullback.snd (opens.f a) (opens.f b) ≫ g b :=
    recovered_agree m (hg a) (hg b) _ _ pullback.condition
  let f := opens.glueMorphisms g equal
  have h (i : cover.I₀) : cover.f i ≫ f = m i := by
    let W : (cover.X i).OpenCover := opens.pullback₁ (cover.f i)
    apply W.hom_ext
    intro a
    let p := W.f a
    let q := opens.pullbackHom (cover.f i) a
    have comm : q ≫ opens.f a = p ≫ cover.f i := opens.pullbackHom_map (cover.f i) a
    change p ≫ cover.f i ≫ f = p ≫ m i
    rw [← Category.assoc, ← comm, Category.assoc, opens.ι_glueMorphisms]
    exact recovered_on_test m (opens.f a) (g a) (hg a) q p comm
  exact ⟨f, h, fun f' h' => fppfCover_hom_ext cover (fun i => (h' i).trans (h i).symm)⟩

end LocalMaps

section ChartDescent

variable {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (m : ∀ i, cover.X i ⟶ Y)
  (compatible : Presieve.Arrows.Compatible (yoneda.obj Y) cover.f m)
  {A : Scheme.{u}} (a : A ⟶ Y) [IsOpenImmersion a]

include compatible in
/-- Local maps over the descended inverse image land in the target chart. -/
private theorem restrictedMap_range (i : cover.I₀) :
    Set.range (cover.pullbackHom (descendedTargetOpen cover m a.opensRange).ι i ≫ m i) ⊆
      Set.range a := by
  rintro _ ⟨t, rfl⟩
  let V := descendedTargetOpen cover m a.opensRange
  have point : cover.f i (cover.pullbackHom V.ι i t) ∈ V := by
    rw [← Scheme.Hom.comp_apply, cover.pullbackHom_map, Scheme.Hom.comp_apply]
    exact ((cover.pullback₁ V.ι).f i t).property
  exact (mem_descendedTargetOpen_iff cover m compatible a.opensRange i _).1 point

/-- The chart factorization of the local morphisms uses the actual chart
open immersion; its composite recovers the original local morphism. -/
private def chartMap (i : cover.I₀) :
    (cover.pullback₁ (descendedTargetOpen cover m a.opensRange).ι).X i ⟶ A :=
  IsOpenImmersion.lift a _ (restrictedMap_range cover m compatible a i)

/-- The factorized local chart maps inherit compatibility. -/
private theorem chartMap_compatible :
    Presieve.Arrows.Compatible (yoneda.obj A)
      (cover.pullback₁ (descendedTargetOpen cover m a.opensRange).ι).f
      (chartMap cover m compatible a) := by
  intro i j T p q w
  change p ≫ chartMap cover m compatible a i = q ≫ chartMap cover m compatible a j
  apply (cancel_mono a).1
  simp only [Category.assoc, chartMap, IsOpenImmersion.lift_fac]
  rw [← Category.assoc p, ← Category.assoc q]
  apply compatible i j T
  rw [Category.assoc, Category.assoc, cover.pullbackHom_map, cover.pullbackHom_map,
    ← Category.assoc, ← Category.assoc, w]

include compatible in
/-- Affine-target descent constructs the map on the descended inverse
image of an affine open chart, with its original recovery equations. -/
private theorem affineChart_recovers [IsAffine A] :
    ∃ g : (descendedTargetOpen cover m a.opensRange).toScheme ⟶ Y, ∀ i,
      (cover.pullback₁ (descendedTargetOpen cover m a.opensRange).ι).f i ≫ g =
        cover.pullbackHom (descendedTargetOpen cover m a.opensRange).ι i ≫ m i := by
  obtain ⟨g, hg, _⟩ := fppfAffineTargetMaps_existUnique_onAnyBase
    (cover.pullback₁ (descendedTargetOpen cover m a.opensRange).ι)
    (chartMap cover m compatible a) (chartMap_compatible cover m compatible a)
  refine ⟨g ≫ a, fun i => ?_⟩
  rw [← Category.assoc, hg]
  exact IsOpenImmersion.lift_fac _ _ _

end ChartDescent

/-- Compatible actual scheme morphisms on an arbitrary fppf cover descend
uniquely to an actual morphism. Affine charts of the target and their
inverse images are constructed from the given family, without additional
assumptions about the target or a descended morphism. -/
theorem fppfSchemeMaps_existUnique
    {X Y : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (m : ∀ i, cover.X i ⟶ Y)
    (compatible : Presieve.Arrows.Compatible (yoneda.obj Y) cover.f m) :
    ∃! g : X ⟶ Y, ∀ i, cover.f i ≫ g = m i := by
  let A := Y.affineOpenCover
  let V (a : A.I₀) := descendedTargetOpen cover m (A.f a).opensRange
  let opens : X.OpenCover :=
    { I₀ := A.I₀
      X := fun a => V a
      f := fun a => (V a).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨?_, inferInstance⟩
        intro x
        obtain ⟨i, z, rfl⟩ := cover.exists_eq x
        obtain ⟨a, t, ht⟩ := A.openCover.exists_eq (m i z)
        have hz : cover.f i z ∈ V a :=
          (mem_descendedTargetOpen_iff cover m compatible (A.f a).opensRange i z).2 ⟨t, ht⟩
        exact ⟨a, ⟨⟨cover.f i z, hz⟩, rfl⟩⟩ }
  have each (a : opens.I₀) : ∃ g : opens.X a ⟶ Y, ∀ i,
      (cover.pullback₁ (opens.f a)).f i ≫ g = cover.pullbackHom (opens.f a) i ≫ m i :=
    affineChart_recovers cover m compatible (A.f a)
  choose g hg using each
  exact recovered_glue m opens g hg

/-- Every scheme represents a type-valued sheaf for the fppf topology.
The proof is the actual unique descent of maps on the covering family. -/
instance fppfTopology_subcanonical : fppfTopology.{u}.Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro Y
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro X S hS
  let cover : FppfCover.{u,u+1} X := ⟨S.preZeroHypercover, S.presieve₀_preZeroHypercover.symm ▸ hS⟩
  have eq : cover.presieve₀ = S := S.presieve₀_preZeroHypercover
  rw [← eq, Presieve.isSheafFor_arrows_iff]
  exact fun m compatible => fppfSchemeMaps_existUnique cover m compatible

end

end SHIGURE.SchemeDescent
