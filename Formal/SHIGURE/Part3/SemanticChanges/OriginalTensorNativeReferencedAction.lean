import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorReferencedReadout
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeAction

/-!
# The original tensor mode on the native referenced theory action

A commuting family of inclusions into the admissible theories fixes the
shared reduct. The actual tensor pullbacks supply the indexed law-model
categories, theory unit and compositor. The original six equations then
read, compose and compare the same independent linear maps.
-/

open CategoryTheory

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal

open OriginalPartII

variable {J : Type j} [Category.{jh} J] {k : Type u} [CommRing k]

/-- The permitted theory indices and the common fixed theory inclusions.
Their commuting triangles are equations of theory arrows, before models
and reference coordinates are chosen. -/
structure FixedTheoryInclusions (J : Type j) [Category.{jh} J] (U : Specified.Presentation k) where
  theory : J ⥤ Specified.Presentation k
  inclusion (a : J) : Specified.Interpretation U (theory.obj a)
  injective (a : J) : Function.Injective (inclusion a).program.onSort
  triangle {a b : J} (f : a ⟶ b) :
    (inclusion a).arrow ≫ theory.map f = (inclusion b).arrow

namespace FixedTheoryInclusions

variable {U : Specified.Presentation k} (D : FixedTheoryInclusions J U) (R₀ : CommAlgCat.{u} k)

/-- The representative of an admissible interpretation in the native theory category. -/
abbrev representative {a b : J} (f : a ⟶ b) : Specified.Interpretation (D.theory.obj a) (D.theory.obj b) :=
  (D.theory.map f).out

/-- The fixed reducts and the strict model pullbacks used by the native
tensor coefficient and theory action. -/
def nativePullbacks :
    NativeTheoryPullbacks.{j,jh,u + 1,u,u + 1,u} J (Specified.Models U R₀) where
  fiber a := Cat.of (Specified.Models (D.theory.obj a) R₀)
  pull f := Specified.pullback (D.representative f) R₀
  pull_id a := by
    change Specified.pullback (D.representative (𝟙 a)) R₀ = 𝟭 (Specified.Models (D.theory.obj a) R₀)
    rw [Specified.nativeQuotientPullback_out, D.theory.map_id]
    exact Specified.nativeQuotientPullback_id (D.theory.obj a) R₀
  pull_comp f g := by
    rw [Specified.nativeQuotientPullback_out, Specified.nativeQuotientPullback_out,
      Specified.nativeQuotientPullback_out, Specified.nativeQuotientPullback_comp, D.theory.map_comp]
  reduct a := Specified.pullback (D.inclusion a) R₀
  triangle {a b} f := by
    rw [Specified.nativeQuotientPullback_out]
    change Specified.nativeQuotientPullback (D.theory.map f) R₀ ⋙
      Specified.nativeQuotientPullback (D.inclusion a).arrow R₀ =
      Specified.nativeQuotientPullback (D.inclusion b).arrow R₀
    rw [Specified.nativeQuotientPullback_comp, D.triangle f]

private theorem sortEq_of_class {E T : Specified.Presentation k} {i j : Specified.Interpretation E T}
    (eq : i.arrow = j.arrow) : i.program.onSort = j.program.onSort := by
  have h : (Specified.interpretationSetoid E T).r i j := Quotient.exact eq
  obtain ⟨w⟩ := h.1
  exact w.sorts

private theorem representative_id_sort (a : J) (s : (D.theory.obj a).signature.SortType) :
    (D.representative (𝟙 a)).program.onSort s = s := by
  have eq : (D.representative (𝟙 a)).arrow = (Specified.Interpretation.id (D.theory.obj a)).arrow :=
    (Quotient.out_eq (D.theory.map (𝟙 a))).trans (D.theory.map_id a)
  exact congrFun (sortEq_of_class eq) s

private theorem representative_comp_sort {a b c : J} (f : a ⟶ b) (g : b ⟶ c)
    (s : (D.theory.obj a).signature.SortType) :
    (D.representative (f ≫ g)).program.onSort s =
      (D.representative g).program.onSort ((D.representative f).program.onSort s) := by
  have eq : (D.representative (f ≫ g)).arrow = ((D.representative g).comp (D.representative f)).arrow :=
    (Quotient.out_eq (D.theory.map (f ≫ g))).trans ((D.theory.map_comp f g).trans
      (congrArg₂ (· ≫ ·) (Quotient.out_eq (D.theory.map f)).symm (Quotient.out_eq (D.theory.map g)).symm))
  exact congrFun (sortEq_of_class eq) s

/-- The native tensor representatives act on the whole family of linear carriers. -/
def nativeCarriers : (D.nativePullbacks R₀).CarrierAction (ModuleCat.{u} R₀) where
  SortType a := (D.theory.obj a).signature.SortType
  carriers a := modelCarriers (D.theory.obj a) R₀
  faithful a := ⟨fun h => ObjectProperty.hom_ext _ (Subtype.ext h)⟩
  onSort f := (D.representative f).program.onSort
  retains f := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro A B h s
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using pullback_carrier_map (D.representative f) h s
  unitSort a s := D.representative_id_sort a s
  compSort f g s := D.representative_comp_sort f g s

variable (M : Specified.Models U R₀)

/-- Coherent action on the actual referenced tensor Law models. -/
abbrev nativeSemantics := (D.nativePullbacks R₀).semantics M

/-- The mode display and its restriction comparison are identities for the
coherent action constructed from the actual referenced pullbacks. -/
def toReferencedAction : ReferencedAction R₀ M (D.nativeSemantics R₀ M) where
  theory := D.theory
  reduct := (D.nativePullbacks R₀).reduct
  Name := U.signature.SortType
  name a := (D.inclusion a).program.onSort
  coordinates a := fixedCoordinatesOfPullback (D.inclusion a) (D.injective a)
  comparison f := eqToIso ((D.nativePullbacks R₀).triangle f)
  display a := CategoryTheory.Equivalence.refl (C := (D.nativePullbacks R₀).Models M a)
  restrict _ := Iso.refl _

/-- Interpret the original tensor variables in the coherent native action. -/
abbrev mode := (D.toReferencedAction R₀ M).primitiveMode

/-- Complete the same original variables using the independent whole-model
reference maps at both endpoints. -/
def rawValues {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics R₀ M) a) (B : theoryFiber (D.nativeSemantics R₀ M) b)
    (H : (D.mode R₀ M).Symbols f A B) : (D.nativeCarriers R₀).Raw f A B :=
  let E := D.toReferencedAction R₀ M
  complete ((E.coordinates a).fixedValue A ((referencedPullback (E.comparison f) M).obj B)) H.val

/-- Completion retains each of the independent variable maps supplied in the original equations. -/
theorem rawValues_variable {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics R₀ M) a) (B : theoryFiber (D.nativeSemantics R₀ M) b)
    (H : (D.mode R₀ M).Symbols f A B) (s : VariableSort ((D.toReferencedAction R₀ M).name a)) :
    D.rawValues R₀ M f A B H s.val = H.val s :=
  complete_variable _ _ s

private theorem displayHom_apply {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics R₀ M) a) (B : theoryFiber (D.nativeSemantics R₀ M) b)
    (x : A ⟶ ((D.nativePullbacks R₀).refPull M f).obj B) :
    (D.toReferencedAction R₀ M).displayHomEquiv f A B x = x :=
  Category.comp_id x

/-- Evaluation in the native action reads exactly the completed original H
on every carrier, with both references and the written target unchanged. -/
theorem evaluate_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics R₀ M) a) (B : theoryFiber (D.nativeSemantics R₀ M) b)
    (H : (D.mode R₀ M).Symbols f A B) (s : (D.nativeCarriers R₀).SortType a) :
    (D.nativeCarriers R₀).component f (B := B) ((D.mode R₀ M).evaluate f A B H) s =
      D.rawValues R₀ M f A B H s := by
  let E := D.toReferencedAction R₀ M
  let i := E.representative f
  let c := E.comparison f
  let d := E.coordinates a
  have eval : (D.mode R₀ M).evaluate f A B H = referencedHomEquiv i d c A B H := by
    apply (E.displayHomEquiv f A B).injective
    change (E.displayHomEquiv f A B) ((E.displayHomEquiv f A B).symm
      (referencedHomEquiv i d c A B H)) = (E.displayHomEquiv f A B) (referencedHomEquiv i d c A B H)
    rw [Equiv.apply_symm_apply, D.displayHom_apply]
  rw [eval]
  change (modelCarriers (D.theory.obj a) R₀).map (referencedHomEquiv i d c A B H).val s ≫
    eqToHom (rfl : (modelCarriers (D.theory.obj b) R₀).obj B.endpoint (i.program.onSort s) = _) = _
  rw [eqToHom_refl, Category.comp_id]
  exact congrFun (OriginalPartII.evaluate_components d c (referencedEquations i d c)
    (referencedEquations_hasPreservingMaps i d c) A B H) s

/-- The groupoid of two-endpoint comparisons of the original six equations
recovers the actual native mixed change groupoid. -/
def equivalence :
    (D.mode R₀ M).Comparisons ≌ ChangeGroupoid (TotalCategory (D.nativeSemantics R₀ M)) :=
  (D.toReferencedAction R₀ M).equivalence

/-- Read the identity symbols from the unit of the actual native action. -/
def unit (a : J) (A : theoryFiber (D.nativeSemantics R₀ M) a) : (D.mode R₀ M).Symbols (𝟙 a) A A :=
  (D.mode R₀ M).recover (𝟙 a) A A (((D.nativeSemantics R₀ M).mapId (.mk (Opposite.op a))).inv.toNatTrans.app A)

/-- Reading the native unit gives the original identity carrier map. -/
theorem unit_component (a : J) (A : theoryFiber (D.nativeSemantics R₀ M) a) (s : (D.nativeCarriers R₀).SortType a) :
    D.rawValues R₀ M (𝟙 a) A A (D.unit R₀ M a A) s =
      eqToHom (congrArg ((modelCarriers (D.theory.obj a) R₀).obj A.endpoint)
        (D.representative_id_sort a s).symm) := by
  rw [← D.evaluate_component, unit, PrimitiveTheoryMode.evaluate_recover]
  exact (D.nativeCarriers R₀).unit_component a A s

/-- The original symbols read the actual native composite as the composition
of the same raw component maps, with the required sort transport. -/
theorem comp_component {A B E : TotalCategory (D.nativeSemantics R₀ M)}
    (f : A.base ⟶ B.base) (g : B.base ⟶ E.base)
    (H : (D.mode R₀ M).Symbols f A.fiber B.fiber) (K : (D.mode R₀ M).Symbols g B.fiber E.fiber)
    (s : (D.nativeCarriers R₀).SortType A.base) :
    D.rawValues R₀ M (f ≫ g) A.fiber E.fiber ((D.mode R₀ M).comp (A := A) (B := B) (C := E) f g H K) s =
      (D.nativeCarriers R₀).composeRaw f g (D.rawValues R₀ M f A.fiber B.fiber H)
        (D.rawValues R₀ M g B.fiber E.fiber K) s := by
  rw [← D.evaluate_component, PrimitiveTheoryMode.comp, PrimitiveTheoryMode.evaluate_recover]
  have components := (D.nativeCarriers R₀).component_comp (M := M) f g
    (A := A.fiber) (B := B.fiber) (E := E.fiber)
    ((D.mode R₀ M).evaluate f A.fiber B.fiber H)
    ((D.mode R₀ M).evaluate g B.fiber E.fiber K) s
  simpa only [NativeTheoryPullbacks.CarrierAction.composeRaw, D.evaluate_component] using components

/-- A mixed comparison is a theory equation and an equation between the
same raw composites for the four original symbolic edges. -/
theorem indexedSquare_iff {A B A' B' : TotalCategory (D.nativeSemantics R₀ M)}
    (f : A.base ⟶ B.base) (g : A'.base ⟶ B'.base)
    (l : A.base ⟶ A'.base) (r : B.base ⟶ B'.base)
    (H : (D.mode R₀ M).Symbols f A.fiber B.fiber) (K : (D.mode R₀ M).Symbols g A'.fiber B'.fiber)
    (L : (D.mode R₀ M).Symbols l A.fiber A'.fiber) (R : (D.mode R₀ M).Symbols r B.fiber B'.fiber) :
    (D.mode R₀ M).arrow ⟨A, B, f, H⟩ ≫ (D.mode R₀ M).arrow ⟨B, B', r, R⟩ =
      (D.mode R₀ M).arrow ⟨A, A', l, L⟩ ≫ (D.mode R₀ M).arrow ⟨A', B', g, K⟩ ↔
    ∃ same : f ≫ r = l ≫ g, ∀ s,
      (D.nativeCarriers R₀).composeRaw f r (D.rawValues R₀ M f A.fiber B.fiber H)
        (D.rawValues R₀ M r B.fiber B'.fiber R) s =
      (D.nativeCarriers R₀).composeRaw l g (D.rawValues R₀ M l A.fiber A'.fiber L)
        (D.rawValues R₀ M g A'.fiber B'.fiber K) s ≫
          eqToHom (congrArg (fun p => ((D.nativeCarriers R₀).carriers B'.base).obj B'.fiber.endpoint
            ((D.nativeCarriers R₀).onSort p s)) same.symm) := by
  simpa only [PrimitiveTheoryMode.arrow, NativeTheoryPullbacks.CarrierAction.composeRaw, D.evaluate_component] using
    (D.nativeCarriers R₀).square_iff ((D.mode R₀ M).arrow ⟨A, B, f, H⟩)
      ((D.mode R₀ M).arrow ⟨A', B', g, K⟩) ((D.mode R₀ M).arrow ⟨A, A', l, L⟩)
      ((D.mode R₀ M).arrow ⟨B, B', r, R⟩)

/-- Independent forward and inverse endpoint symbols satisfy the raw theory
and carrier tests for a comparison of two original symbolic changes. -/
def RawComparison {x y : (D.mode R₀ M).Object}
    (a : (D.mode R₀ M).EndpointComparison x.source y.source)
    (b : (D.mode R₀ M).EndpointComparison x.target y.target) : Prop :=
  ∃ same : x.interpretation ≫ b.theory.hom = a.theory.hom ≫ y.interpretation, ∀ s,
    (D.nativeCarriers R₀).composeRaw x.interpretation b.theory.hom
      (D.rawValues R₀ M x.interpretation x.source.fiber x.target.fiber x.symbols)
      (D.rawValues R₀ M b.theory.hom x.target.fiber y.target.fiber b.forward) s =
    (D.nativeCarriers R₀).composeRaw a.theory.hom y.interpretation
      (D.rawValues R₀ M a.theory.hom x.source.fiber y.source.fiber a.forward)
      (D.rawValues R₀ M y.interpretation y.source.fiber y.target.fiber y.symbols) s ≫
      eqToHom (congrArg (fun p => ((D.nativeCarriers R₀).carriers y.target.base).obj y.target.fiber.endpoint
        ((D.nativeCarriers R₀).onSort p s)) same.symm)

private theorem rawComparison_iff (x y : (D.mode R₀ M).Comparisons)
    (a : (D.mode R₀ M).EndpointComparison x.source y.source)
    (b : (D.mode R₀ M).EndpointComparison x.target y.target) :
    (D.mode R₀ M).arrow x ≫ ((D.mode R₀ M).endpointIso b).hom =
      ((D.mode R₀ M).endpointIso a).hom ≫ (D.mode R₀ M).arrow y ↔
      D.RawComparison R₀ M (x := x) (y := y) a b :=
  D.indexedSquare_iff R₀ M x.interpretation y.interpretation a.theory.hom b.theory.hom
    x.symbols y.symbols a.forward b.forward

/-- Inverting the two endpoint comparisons gives the reverse raw square
on their original backward symbols. -/
theorem RawComparison.backward {x y : (D.mode R₀ M).Comparisons}
    (a : (D.mode R₀ M).EndpointComparison x.source y.source)
    (b : (D.mode R₀ M).EndpointComparison x.target y.target)
    (square : D.RawComparison R₀ M (x := x) (y := y) a b) :
    ∃ same : y.interpretation ≫ b.theory.inv = a.theory.inv ≫ x.interpretation, ∀ s,
      (D.nativeCarriers R₀).composeRaw y.interpretation b.theory.inv
        (D.rawValues R₀ M y.interpretation y.source.fiber y.target.fiber y.symbols)
        (D.rawValues R₀ M b.theory.inv y.target.fiber x.target.fiber b.backward) s =
      (D.nativeCarriers R₀).composeRaw a.theory.inv x.interpretation
        (D.rawValues R₀ M a.theory.inv y.source.fiber x.source.fiber a.backward)
        (D.rawValues R₀ M x.interpretation x.source.fiber x.target.fiber x.symbols) s ≫
        eqToHom (congrArg (fun p => ((D.nativeCarriers R₀).carriers x.target.base).obj x.target.fiber.endpoint
          ((D.nativeCarriers R₀).onSort p s)) same.symm) := by
  let P := D.mode R₀ M
  let i := P.endpointIso a
  let j := P.endpointIso b
  have forward : P.arrow x ≫ j.hom = i.hom ≫ P.arrow y :=
    (D.rawComparison_iff R₀ M x y a b).mpr square
  have backward : P.arrow y ≫ j.inv = i.inv ≫ P.arrow x := by
    calc
      P.arrow y ≫ j.inv = 𝟙 _ ≫ (P.arrow y ≫ j.inv) := (Category.id_comp _).symm
      _ = (i.inv ≫ i.hom) ≫ (P.arrow y ≫ j.inv) := by rw [Iso.inv_hom_id]
      _ = i.inv ≫ (i.hom ≫ P.arrow y) ≫ j.inv := by simp only [Category.assoc]
      _ = i.inv ≫ (P.arrow x ≫ j.hom) ≫ j.inv := by rw [forward]
      _ = i.inv ≫ P.arrow x := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (D.indexedSquare_iff R₀ M y.interpretation x.interpretation a.theory.inv b.theory.inv
    y.symbols x.symbols a.backward b.backward).mp backward

/-- Read and reconstruct every mixed comparison from the two endpoint
symbol pairs and the raw theory and carrier equations. -/
def rawComparisonHomEquiv (x y : (D.mode R₀ M).Comparisons) :
    {ab : (D.mode R₀ M).EndpointComparison x.source y.source ×
      (D.mode R₀ M).EndpointComparison x.target y.target //
      D.RawComparison R₀ M (x := x) (y := y) ab.1 ab.2} ≃ (x ⟶ y) := by
  let P := D.mode R₀ M
  let e : {ab : P.EndpointComparison x.source y.source × P.EndpointComparison x.target y.target //
      D.RawComparison R₀ M (x := x) (y := y) ab.1 ab.2} ≃ P.Square x y :=
    { toFun := fun ab => by
        have sq := (P.comparison_iff x y _ _).mp ((D.rawComparison_iff R₀ M x y _ _).mpr ab.property)
        exact ⟨ab.val.1, ab.val.2, sq.choose, sq.choose_spec⟩
      invFun := fun sq => ⟨(sq.left, sq.right), (D.rawComparison_iff R₀ M x y _ _).mp
        ((P.comparison_iff x y _ _).mpr ⟨sq.theory, sq.state⟩)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun sq => by
        cases sq
        rfl }
  exact e.trans (P.squareEquiv x y)

end FixedTheoryInclusions
end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal
