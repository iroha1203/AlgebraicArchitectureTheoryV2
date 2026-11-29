import Formal.SHIGURE.Part2.Quotient.SchemeRepresentedGeometry
import Formal.SHIGURE.Part2.Quotient.CharacteristicTwoGeometry
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Data.ZMod.Basic

/-! # Positive and negative witnesses for the scheme geometry predicates

These examples test the literal predicates of Chapter 6.4 on native schemes
and actual all-scheme pseudofunctors. They support the instance-pair checks
of the Lean quality standard; no geometry conclusion is supplied as data.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section
universe u

/-- Identity morphisms are actual nilpotent closed immersions: their kernel ideal sheaf is zero. -/
theorem identity_isNilpotentClosedImmersion (T : Scheme.{u}) :
    IsNilpotentClosedImmersion (𝟙 T) := by
  refine ⟨inferInstance, 1, ?_⟩
  apply Scheme.IdealSheafData.ext
  funext U
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
    Scheme.Hom.ker_eq_bot_of_isIso, Scheme.IdealSheafData.ideal_bot, pow_one]
  rfl

/-- The identity of the integer spectrum supplies a nonempty positive lifting witness. -/
theorem integerSpectrum_identity_hasLocalNilpotentLifting :
    HasLocalNilpotentLifting (𝟙 (Spec (CommRingCat.of ℤ))) :=
  (smooth_iff_lfp_localNilpotentLifting _).mp inferInstance |>.2

/-- Nilpotence of an actual ideal sheaf forces its support to be the full scheme. -/
private theorem example_support_of_nilpotent {T : Scheme.{u}}
    (I : T.IdealSheafData) (hI : IsNilpotent I) : I.support = ⊤ := by
  obtain ⟨n, hn⟩ := hI
  cases n with
  | zero =>
      have hsupport : (⊥ : TopologicalSpace.Closeds T) = ⊤ :=
        congrArg Scheme.IdealSheafData.support hn
      apply top_unique
      rw [← hsupport]
      exact bot_le
  | succ n =>
      have hsupport := congrArg Scheme.IdealSheafData.support hn
      simpa only [Scheme.IdealSheafData.support_pow_succ,
        Scheme.IdealSheafData.support_bot] using hsupport

/-- Every nilpotent closed immersion is surjective on the actual underlying points. -/
private theorem example_nilpotent_surjective {X T : Scheme.{u}} (i : X ⟶ T)
    (hi : IsNilpotentClosedImmersion i) : Surjective i := by
  letI : IsClosedImmersion i := hi.1
  have hsupport := example_support_of_nilpotent i.ker hi.2
  have hrange : Set.range i = Set.univ := by
    rw [← i.isClosedEmbedding.isClosed_range.closure_eq, ← i.support_ker, hsupport]
    rfl
  exact ⟨Set.range_eq_univ.mp hrange⟩

/-- The empty closed subscheme of the nonempty integer spectrum is not a nilpotent thickening. -/
theorem integerSpectrum_empty_not_isNilpotentClosedImmersion :
    ¬ IsNilpotentClosedImmersion (Scheme.emptyTo (Spec (CommRingCat.of ℤ))) := by
  intro h
  have hs := example_nilpotent_surjective _ h
  let x : Spec (CommRingCat.of ℤ) := Classical.choice inferInstance
  obtain ⟨z, _⟩ := hs.surj x
  exact isEmptyElim z

/-- The ordinary closed characteristic-two point of the integer spectrum. -/
def characteristicTwoPoint : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- A flat integer module cannot be the characteristic-two ring: multiplication by two must be injective. -/
private theorem zmodTwo_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2)
    ((isRegular_iff_ne_zero).2 (show (2 : ℤ) ≠ 0 by decide))
  have hh : (1 : ZMod 2) = 0 := hreg (by decide : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0)
  exact one_ne_zero hh

/-- The actual characteristic-two point is not flat over the integer spectrum. -/
theorem characteristicTwoPoint_not_flat : ¬ Flat characteristicTwoPoint := by
  intro h
  have hr : (Int.castRingHom (ZMod 2)).Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mp h
  exact zmodTwo_not_flat ((RingHom.flat_algebraMap_iff).mp hr)

/-- The characteristic-two closed point is of finite presentation over the integer spectrum. -/
theorem characteristicTwoPoint_lfp : LocallyOfFinitePresentation characteristicTwoPoint := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
  apply RingHom.FinitePresentation.of_finiteType.mp
  exact RingHom.FiniteType.of_surjective _ (ZMod.intCast_surjective (n := 2))

/-- The characteristic-two point fails the literal local nilpotent lifting property. -/
theorem characteristicTwoPoint_not_hasLocalNilpotentLifting :
    ¬ HasLocalNilpotentLifting characteristicTwoPoint := by
  intro h
  haveI : Smooth characteristicTwoPoint :=
    (smooth_iff_lfp_localNilpotentLifting _).mpr ⟨characteristicTwoPoint_lfp, h⟩
  exact characteristicTwoPoint_not_flat inferInstance


/-- Lifted discrete arrows retain their actual native uniqueness. -/
private instance examples_liftedDiscrete_hom_subsingleton {A : Type u}
    (x y : ULift.{u+1} (Discrete A)) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (x.down ⟶ y.down))

/-- The large discrete fiber of any set is an actual groupoid. -/
private theorem examples_liftedDiscrete_isGroupoid (A : Type u) :
    IsGroupoid (ULift.{u+1} (Discrete A)) := by
  refine ⟨fun {x y} f => ?_⟩
  have h : x = y := ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom f))
  subst y
  have hf : f = 𝟙 x := Subsingleton.elim _ _
  subst f
  infer_instance

/-- A genuine constant category-valued pseudofunctor on every test scheme. -/
def constantCategorySchemePF (C : Cat.{u,u+1}) : SchemePF.{u} :=
  ((Functor.const (Scheme.{u})ᵒᵖ).obj C).toPseudoFunctor'

/-- A functor to a thin category gives its actual constant strong transformation. -/
def constantCategorySchemeMap {C D : Cat.{u,u+1}}
    [∀ x y : D, Subsingleton (x ⟶ y)] (f : C ⟶ D) :
    (constantCategorySchemePF C).StrongTrans (constantCategorySchemePF D) where
  app _ := f
  naturality _ := Cat.Hom.isoMk (f.toFunctor.leftUnitor ≪≫ f.toFunctor.rightUnitor.symm)
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Subsingleton.elim _ _
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Subsingleton.elim _ _
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Subsingleton.elim _ _

/-- The constant ordered two-object category retains its noninvertible arrow on every test scheme. -/
def orderedTwoPointPF : SchemePF.{0} :=
  constantCategorySchemePF (Cat.of (ULift.{1} (Fin 2)))

/-- The constant terminal groupoid used as the target of the counterexamples. -/
def constantTerminalPF : SchemePF.{0} :=
  constantCategorySchemePF (Cat.of (ULift.{1} (Discrete PUnit)))

/-- The unique functor from the actual ordered two-object category to the terminal groupoid. -/
def orderedTwoPointToTerminal : orderedTwoPointPF.StrongTrans constantTerminalPF := by
  letI : ∀ x y : ULift.{1} (Discrete PUnit), Subsingleton (x ⟶ y) :=
    fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  exact constantCategorySchemeMap
    ((Functor.const _).obj (ULift.up (Discrete.mk PUnit.unit))).toCatHom

/-- The arrow zero to one in the constant ordered category has no inverse. -/
theorem orderedTwoPointPF_not_groupoid (T : Scheme.{0}) :
    ¬ IsGroupoid (Fiber orderedTwoPointPF T) := by
  change ¬ IsGroupoid (ULift.{1} (Fin 2))
  intro h
  letI := h
  let a : ULift.{1} (Fin 2) := ULift.up (0 : Fin 2)
  let b : ULift.{1} (Fin 2) := ULift.up (1 : Fin 2)
  let f : a ⟶ b := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
  let g : b ⟶ a := inv f
  have hh : (1 : Fin 2) ≤ 0 := leOfHom g
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hh

/-- Evaluation of actual modifications at one fiber is an ordinary functor. -/
private def strongTransEvaluation (F G : SchemePF.{u}) (T : Scheme.{u}) :
    (F ⟶ G) ⥤ (F.obj (.mk (op T)) ⟶ G.obj (.mk (op T))) where
  obj f := f.app (.mk (op T))
  map m := m.as.app (.mk (op T))

/-- An actual pseudofunctor equivalence induces its actual equivalence on every fiber. -/
private def equivalenceOnFiber {F G : SchemePF.{u}}
    (e : Bicategory.Equivalence F G) (T : Scheme.{u}) : Fiber F T ≌ Fiber G T :=
  CategoryTheory.Equivalence.mk (e.hom.app (.mk (op T))).toFunctor
    (e.inv.app (.mk (op T))).toFunctor
    (Cat.Hom.toNatIso ((strongTransEvaluation F F T).mapIso e.unit))
    (Cat.Hom.toNatIso ((strongTransEvaluation G G T).mapIso e.counit))

/-- Actual represented spaces have groupoid fibers, and equivalences reflect this property. -/
private theorem algebraicSpace_fibers_groupoid {F : SchemePF.{u}}
    (h : IsAlgebraicSpace F) (T : Scheme.{u}) : IsGroupoid (Fiber F T) := by
  obtain ⟨A, ⟨e⟩⟩ := h
  haveI : IsGroupoid (Fiber A.pseudofunctor T) :=
    examples_liftedDiscrete_isGroupoid (A.sheaf.val.obj (op T))
  exact isGroupoid_of_reflects_iso (equivalenceOnFiber e T).inverse

/-- The native scheme sheaf with its identity étale presentation is an algebraic space. -/
theorem representedScheme_isAlgebraicSpace (T : Scheme.{u}) :
    IsAlgebraicSpace (representedScheme T) :=
  ⟨representedSchemeAlgebraicSpace T, ⟨Bicategory.Equivalence.id _⟩⟩

/-- The constant non-groupoid category is not equivalent to an algebraic-space sheaf. -/
theorem orderedTwoPointPF_not_isAlgebraicSpace : ¬ IsAlgebraicSpace orderedTwoPointPF := by
  intro h
  exact orderedTwoPointPF_not_groupoid (Spec (CommRingCat.of ℤ))
    (algebraicSpace_fibers_groupoid h _)

/-- The actual groupoid-fiber condition excludes the ordered two-object category from algebraic stacks. -/
theorem orderedTwoPointPF_not_isAlgebraicStack : ¬ IsAlgebraicStack orderedTwoPointPF := by
  intro h
  exact orderedTwoPointPF_not_groupoid (Spec (CommRingCat.of ℤ)) (h.1 _)


/-- Any actual scheme representation has groupoid fibers through its constructed equivalence. -/
private theorem schemeRepresentation_fiber_groupoid {T : Scheme.{u}} {H : SchemePF.{u}}
    {q : H.StrongTrans (representedScheme T)} (r : SchemeRepresentationOver H q)
    (S : Scheme.{u}) : IsGroupoid (Fiber H S) := by
  haveI := representedScheme_isGroupoid r.total S
  exact isGroupoid_of_reflects_iso (equivalenceOnFiber r.equivalence S).inverse

/-- Any actual space representation has groupoid fibers through its constructed equivalence. -/
private theorem spaceRepresentation_fiber_groupoid {T : Scheme.{u}} {H : SchemePF.{u}}
    {q : H.StrongTrans (representedScheme T)} (r : SpaceRepresentationOver H q)
    (S : Scheme.{u}) : IsGroupoid (Fiber H S) := by
  haveI := algebraicSpace_fibers_groupoid
    (F := r.total.pseudofunctor) ⟨r.total, ⟨Bicategory.Equivalence.id _⟩⟩ S
  exact isGroupoid_of_reflects_iso (equivalenceOnFiber r.equivalence S).inverse

/-- The actual two-fiber of the ordered-category map retains the noninvertible arrow zero to one. -/
private theorem orderedTwoPoint_testFiber_not_groupoid (T : Scheme.{0}) :
    ¬ IsGroupoid (Fiber (twoFiberProduct orderedTwoPointToTerminal
      (schemePoint constantTerminalPF (T := T) (ULift.up (Discrete.mk PUnit.unit) : Fiber constantTerminalPF T))) T) := by
  intro h
  letI := h
  letI : ∀ x y : Fiber constantTerminalPF T, Subsingleton (x ⟶ y) :=
    fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  let C := twoFiberProduct orderedTwoPointToTerminal
    (schemePoint constantTerminalPF (T := T) (ULift.up (Discrete.mk PUnit.unit) : Fiber constantTerminalPF T))
  let a : Fiber C T := ⟨⟨ULift.up (0 : Fin 2), ULift.up (Discrete.mk (𝟙 T)), 𝟙 _⟩, inferInstance⟩
  let b : Fiber C T := ⟨⟨ULift.up (1 : Fin 2), ULift.up (Discrete.mk (𝟙 T)), 𝟙 _⟩, inferInstance⟩
  let f : a ⟶ b := ObjectProperty.homMk {
    left := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    right := 𝟙 _
    w := Subsingleton.elim _ _ }
  let g : b ⟶ a := inv f
  have hh : (1 : Fin 2) ≤ 0 := leOfHom g.hom.left
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hh

/-- The ordered test fiber has no actual scheme representation over its original test scheme. -/
theorem orderedTwoPoint_testFiber_no_schemeRepresentation (T : Scheme.{0}) :
    ¬ Nonempty (SchemeRepresentationOver
      (twoFiberProduct orderedTwoPointToTerminal
        (schemePoint constantTerminalPF (T := T) (ULift.up (Discrete.mk PUnit.unit))))
      (twoFiberProjection₂ orderedTwoPointToTerminal
        (schemePoint constantTerminalPF (T := T) (ULift.up (Discrete.mk PUnit.unit))))) := by
  rintro ⟨r⟩
  exact orderedTwoPoint_testFiber_not_groupoid T (schemeRepresentation_fiber_groupoid r T)

/-- The same actual non-groupoid test fiber also has no algebraic-space representation. -/
theorem orderedTwoPoint_testFiber_no_spaceRepresentation (T : Scheme.{0}) :
    ¬ Nonempty (SpaceRepresentationOver
      (twoFiberProduct orderedTwoPointToTerminal
        (schemePoint constantTerminalPF (T := T) (ULift.up (Discrete.mk PUnit.unit))))
      (twoFiberProjection₂ orderedTwoPointToTerminal
        (schemePoint constantTerminalPF (T := T) (ULift.up (Discrete.mk PUnit.unit))))) := by
  rintro ⟨r⟩
  exact orderedTwoPoint_testFiber_not_groupoid T (spaceRepresentation_fiber_groupoid r T)

/-- Representability by schemes fails for the genuine non-groupoid category-valued map. -/
theorem orderedTwoPointToTerminal_not_representableBySchemes :
    ¬ RepresentableBySchemes orderedTwoPointToTerminal := by
  intro h
  let T := Spec (CommRingCat.of ℤ)
  obtain ⟨r⟩ := h T (ULift.up (Discrete.mk PUnit.unit))
  exact orderedTwoPoint_testFiber_not_groupoid T (schemeRepresentation_fiber_groupoid r T)

/-- Algebraic-space representability also excludes the actual non-groupoid two-fiber. -/
theorem orderedTwoPointToTerminal_not_representableBySpaces :
    ¬ RepresentableBySpaces orderedTwoPointToTerminal := by
  intro h
  let T := Spec (CommRingCat.of ℤ)
  obtain ⟨r⟩ := h T (ULift.up (Discrete.mk PUnit.unit))
  exact orderedTwoPoint_testFiber_not_groupoid T (spaceRepresentation_fiber_groupoid r T)

/-- The smoothness property requires an actual scheme representation and therefore fails on this map. -/
theorem orderedTwoPointToTerminal_not_representablySmooth :
    ¬ RepresentablySmooth orderedTwoPointToTerminal := by
  intro h
  apply orderedTwoPointToTerminal_not_representableBySchemes
  intro T x
  obtain ⟨r, _⟩ := h T x
  exact ⟨r⟩

/-- Representable surjectivity likewise fails for the actual non-groupoid fiber. -/
theorem orderedTwoPointToTerminal_not_representablySurjective :
    ¬ RepresentablySurjective orderedTwoPointToTerminal := by
  intro h
  apply orderedTwoPointToTerminal_not_representableBySchemes
  intro T x
  obtain ⟨r, _⟩ := h T x
  exact ⟨r⟩

/-- Space-represented smoothness fails before imposing any chart conditions on the non-groupoid fiber. -/
theorem orderedTwoPointToTerminal_not_spaceRepresentablySmooth :
    ¬ SpaceRepresentablySmooth orderedTwoPointToTerminal := by
  intro h
  apply orderedTwoPointToTerminal_not_representableBySpaces
  intro T x
  obtain ⟨r, _⟩ := h T x
  exact ⟨r⟩

/-- The constant empty category supplies an actual map with no local objects. -/
def constantEmptyToTerminal :
    (constantCategorySchemePF (Cat.of (ULift.{1} (Discrete PEmpty)))).StrongTrans constantTerminalPF := by
  letI : ∀ x y : ULift.{1} (Discrete PUnit), Subsingleton (x ⟶ y) :=
    fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  exact constantCategorySchemeMap
    ((Functor.const _).obj (ULift.up (Discrete.mk PUnit.unit))).toCatHom

/-- No fppf cover of the nonempty integer spectrum can produce an object of the empty category. -/
theorem constantEmptyToTerminal_not_locallyEssentiallySurjective :
    ¬ LocallyEssentiallySurjective constantEmptyToTerminal := by
  intro h
  let T := Spec (CommRingCat.of ℤ)
  obtain ⟨cover, hc⟩ := h T (ULift.up (Discrete.mk PUnit.unit))
  let z : T := Classical.choice inferInstance
  obtain ⟨i, _, _⟩ := cover.exists_eq z
  obtain ⟨x, _⟩ := hc i
  exact x.down.as.elim


/-- The native represented identity map is an actual equivalence on every thin point fiber. -/
private def representedIdentityMapAppIso (X : Scheme.{u})
    (a : LocallyDiscrete (Scheme.{u})ᵒᵖ) :
    ((representedSchemeMap (𝟙 X)).app a).toFunctor ≅ 𝟭 ((representedScheme X).obj a) :=
  NatIso.ofComponents (fun x => eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    change x.down.as ≫ 𝟙 X = x.down.as
    exact Category.comp_id _)) (by
      intro x y m
      exact (examples_liftedDiscrete_hom_subsingleton _ _).elim _ _)

/-- Every actual test two-fiber of a native identity scheme map is represented by T with projection id. -/
def representedSchemeIdentityMapRepresentation (X : Scheme.{u}) {T : Scheme.{u}}
    (x : Fiber (representedScheme X) T) :
    SchemeRepresentationOver
      (twoFiberProduct (representedSchemeMap (𝟙 X)) (schemePoint (representedScheme X) x))
      (twoFiberProjection₂ (representedSchemeMap (𝟙 X)) (schemePoint (representedScheme X) x)) := by
  letI : ∀ a (x y : (representedScheme X).obj a), Subsingleton (x ⟶ y) :=
    fun _ x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  exact thinFiberEquivalenceRepresentation (representedSchemeMap (𝟙 X))
    (fun _ => CategoryTheory.Equivalence.refl) (representedIdentityMapAppIso X) x

/-- A concrete native represented scheme morphism satisfies scheme representability on all tests. -/
theorem representedSchemeIdentityMap_representable (X : Scheme.{u}) :
    RepresentableBySchemes (representedSchemeMap (𝟙 X)) :=
  fun _ x => ⟨representedSchemeIdentityMapRepresentation X x⟩

/-- The actual represented identity scheme map has native smooth identity test projections. -/
theorem representedSchemeIdentityMap_smooth (X : Scheme.{u}) :
    RepresentablySmooth (representedSchemeMap (𝟙 X)) := by
  intro T x
  refine ⟨representedSchemeIdentityMapRepresentation X x, ?_⟩
  change Smooth (𝟙 T)
  infer_instance

/-- The actual represented identity scheme map has native surjective identity test projections. -/
theorem representedSchemeIdentityMap_surjective (X : Scheme.{u}) :
    RepresentablySurjective (representedSchemeMap (𝟙 X)) := by
  intro T x
  refine ⟨representedSchemeIdentityMapRepresentation X x, ?_⟩
  change Surjective (𝟙 T)
  infer_instance

/-- The nonempty integer spectrum supplies a concrete positive algebraic-space smoothness witness. -/
theorem integerSpectrum_identity_smoothOver :
    (representedSchemeAlgebraicSpace (Spec (CommRingCat.of ℤ))).SmoothOver
      (representedSchemeMap (𝟙 (Spec (CommRingCat.of ℤ)))) :=
  representedScheme_smoothOver _ inferInstance


/-- The actual empty scheme morphism to Spec ℤ fails representable surjectivity on its identity test. -/
theorem emptyIntegerSpectrum_not_representablySurjective :
    ¬ RepresentablySurjective
      (representedSchemeMap (Scheme.emptyTo (Spec (CommRingCat.of ℤ)))) := by
  intro h
  let T := Spec (CommRingCat.of ℤ)
  obtain ⟨r, hr⟩ := h T (ULift.up (Discrete.mk (𝟙 T)))
  let z := (r.equivalence.hom.app (.mk (op r.total))).toFunctor.obj
    (ULift.up (Discrete.mk (𝟙 r.total)))
  let a : r.total ⟶ (∅ : Scheme) := z.obj.left.down.as
  haveI : IsEmpty r.total := Function.isEmpty (fun x => a x)
  let y : T := Classical.choice inferInstance
  obtain ⟨x, _⟩ := hr.surj y
  exact isEmptyElim x

end
end SHIGURE.StackGeometry
