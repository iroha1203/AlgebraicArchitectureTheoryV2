import Formal.SHIGURE.Part2.Schemes.FppfEpimorphisms

/-! # Locality and pullback of actual residual-source annihilation

These ordinary diagram lemmas retain the full source module. Cartesian
source comparisons transport zero composites, while the actual fppf
comparison detects their vanishing from a genuine covering family.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualAnnihilationLocality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
universe u

/-- A commuting inclusion and valuation square transports annihilation
through actual invertible source and scalar comparisons. -/
theorem annihilation_pullback_iff {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)
    {M A V : C} {N B W : D} (i : M ⟶ A) (v : A ⟶ V)
    (j : N ⟶ B) (w : B ⟶ W) (s : F.obj M ⟶ N) [IsIso s]
    (a : F.obj A ⟶ B) (t : F.obj V ⟶ W) [IsIso t]
    (inclusion : F.map i ≫ a = s ≫ j) (valuation : a ≫ w = F.map v ≫ t) :
    F.map (i ≫ v) = 0 ↔ j ≫ w = 0 := by
  have square : s ≫ (j ≫ w) = F.map (i ≫ v) ≫ t := by
    rw [← Category.assoc, ← inclusion, Category.assoc, valuation,
      ← Category.assoc, ← F.map_comp]
  constructor
  · intro h
    apply (cancel_epi s).1
    rw [square, h, zero_comp, comp_zero]
  · intro h
    apply (cancel_mono t).1
    rw [← square, h, comp_zero, zero_comp]

/-- Actual quasi-coherent module maps vanish when they vanish after
pullback to every member of an original fppf cover. -/
theorem moduleHom_eq_zero_of_fppf_pullbacks {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) (qcM : IsQuasiCoherentModule M) (qcN : IsQuasiCoherentModule N)
    (cover : FppfCover.{u,u} X)
    (localZero : ∀ i, (Scheme.Modules.pullback (cover.f i)).map f = 0) : f = 0 := by
  let Q := quasiCoherentModulesPseudofunctor.{u}
  let M' : Q.obj (.mk (op X)) := ⟨M,qcM⟩
  let N' : Q.obj (.mk (op X)) := ⟨N,qcN⟩
  let q : M' ⟶ N' := ObjectProperty.homMk f
  let z : M' ⟶ N' := ObjectProperty.homMk (0 : M ⟶ N)
  let K := fppfModuleComparison cover
  haveI : K.Faithful := fppfComparison_faithful cover
  have h : K.map q = K.map z := by
    apply DescentData.hom_ext
    intro i
    apply ((quasiCoherentModulesProperty.prop (.mk (op (cover.X i)))).ι).map_injective
    change (Scheme.Modules.pullback (cover.f i)).map f =
      (Scheme.Modules.pullback (cover.f i)).map (0 : M ⟶ N)
    simpa only [Functor.map_zero] using localZero i
  exact congrArg (fun a : M' ⟶ N' => a.hom) (K.map_injective h)

end SHIGURE.StackQuantities.ResidualAnnihilationLocality
