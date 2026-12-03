import Formal.SHIGURE.Part3.SemanticChanges.CopyingReferencedReadout
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeAction

/-!
# The original copying mode on the native referenced theory action

A commuting family of inclusions into the admissible theories fixes the
shared reduct. The actual copying pullbacks supply the indexed law-model
categories, theory unit and compositor. The original six equations then
read, compose and compare the same independent sheaf maps.
-/

open AlgebraicGeometry CategoryTheory

universe u j jh

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms

open OriginalPartII

variable {J : Type j} [Category.{jh} J]

/-- The permitted theory indices and the common fixed theory inclusions.
Their commuting triangles are equations of theory arrows, before models
and reference coordinates are chosen. -/
structure FixedTheoryInclusions (J : Type j) [Category.{jh} J] (U : Theory.{u}) where
  theory : J ⥤ Theory.{u}
  inclusion (a : J) : Interpretation U (theory.obj a)
  injective (a : J) : Function.Injective (inclusion a).onSort
  triangle {a b : J} (f : a ⟶ b) :
    (Quotient.mk _ (inclusion a) : U ⟶ theory.obj a) ≫ theory.map f = Quotient.mk _ (inclusion b)

namespace FixedTheoryInclusions

variable {U : Theory.{u}} (D : FixedTheoryInclusions J U) (S : Scheme.{u})

/-- The representative of an admissible interpretation in the native theory category. -/
abbrev representative {a b : J} (f : a ⟶ b) : Interpretation (D.theory.obj a) (D.theory.obj b) :=
  (D.theory.map f).out

private theorem out_pullback {E T : Theory.{u}} (f : E ⟶ T) :
    CopyingTheory.pullback f.out S = CopyingTheory.quotientPullback f S :=
  congrArg (fun g : E ⟶ T => CopyingTheory.quotientPullback g S) (Quotient.out_eq f)

private theorem quotient_comp {E T W : Theory.{u}} (f : E ⟶ T) (g : T ⟶ W) :
    CopyingTheory.quotientPullback g S ⋙ CopyingTheory.quotientPullback f S =
      CopyingTheory.quotientPullback (f ≫ g) S :=
  Quotient.inductionOn₂ (motive := fun f g =>
    CopyingTheory.quotientPullback g S ⋙ CopyingTheory.quotientPullback f S =
      CopyingTheory.quotientPullback (f ≫ g) S)
    f g (fun i j => CopyingTheory.pullback_composition (B := S) i j)

/-- The fixed reducts and the strict model pullbacks used by the native
copying coefficient and theory action. -/
def nativePullbacks :
    NativeTheoryPullbacks.{j,jh,u + 1,u + 1,u + 1,u + 1} J (CopyingTheory.Models U S) where
  fiber a := Cat.of (CopyingTheory.Models (D.theory.obj a) S)
  pull f := CopyingTheory.pullback (D.representative f) S
  pull_id a := by
    rw [out_pullback, D.theory.map_id]
    exact CopyingTheory.pullback_identity S
  pull_comp f g := by
    rw [out_pullback, out_pullback, out_pullback, quotient_comp, D.theory.map_comp]
  reduct a := CopyingTheory.pullback (D.inclusion a) S
  triangle {a b} f := by
    rw [out_pullback]
    change CopyingTheory.quotientPullback (D.theory.map f) S ⋙
      CopyingTheory.quotientPullback (Quotient.mk _ (D.inclusion a)) S =
      CopyingTheory.quotientPullback (Quotient.mk _ (D.inclusion b)) S
    rw [quotient_comp, D.triangle f]

private theorem sortEq_of_class {E T : Theory.{u}} {i k : Interpretation E T}
    (eq : (Quotient.mk _ i : E ⟶ T) = Quotient.mk _ k) : i.onSort = k.onSort :=
  (show i.Equivalent k from Quotient.exact eq).1

private theorem representative_id_sort (a : J) (s : (D.theory.obj a).signature.SortType) :
    (D.representative (𝟙 a)).onSort s = s := by
  have eq : (Quotient.mk _ (D.representative (𝟙 a)) : D.theory.obj a ⟶ D.theory.obj a) =
      Quotient.mk _ (Interpretation.identity (D.theory.obj a)) :=
    (Quotient.out_eq (D.theory.map (𝟙 a))).trans (D.theory.map_id a)
  exact congrFun (sortEq_of_class eq) s

private theorem representative_comp_sort {a b c : J} (f : a ⟶ b) (g : b ⟶ c)
    (s : (D.theory.obj a).signature.SortType) :
    (D.representative (f ≫ g)).onSort s = (D.representative g).onSort ((D.representative f).onSort s) := by
  have eq : (Quotient.mk _ (D.representative (f ≫ g)) : D.theory.obj a ⟶ D.theory.obj c) =
      Quotient.mk _ ((D.representative g).comp (D.representative f)) := by
    exact (Quotient.out_eq (D.theory.map (f ≫ g))).trans ((D.theory.map_comp f g).trans
      (congrArg₂ (· ≫ ·) (Quotient.out_eq (D.theory.map f)).symm (Quotient.out_eq (D.theory.map g)).symm))
  exact congrFun (sortEq_of_class eq) s

/-- The native copying representatives act on the whole family of sheaf carriers. -/
def nativeCarriers : (D.nativePullbacks S).CarrierAction (Copying.ZariskiSheaf S) where
  SortType a := (D.theory.obj a).signature.SortType
  carriers a := modelCarriers (D.theory.obj a) S
  faithful a := ⟨fun h => ObjectProperty.hom_ext _ (SheafStructure.Hom.ext h)⟩
  onSort f := (D.representative f).onSort
  retains f := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro A B h s
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using pullback_carrier_map (D.representative f) h s
  unitSort a s := D.representative_id_sort a s
  compSort f g s := D.representative_comp_sort f g s

variable (M : CopyingTheory.Models U S)

/-- Coherent action on the actual referenced copying Law models. -/
abbrev nativeSemantics := (D.nativePullbacks S).semantics M

/-- The mode display and its restriction comparison are identities for the
coherent action constructed from the actual referenced pullbacks. -/
def toReferencedAction : ReferencedAction S M (D.nativeSemantics S M) where
  theory := D.theory
  reduct := (D.nativePullbacks S).reduct
  Name := U.signature.SortType
  name a := (D.inclusion a).onSort
  coordinates a := fixedCoordinatesOfPullback (D.inclusion a) (D.injective a)
  comparison f := eqToIso ((D.nativePullbacks S).triangle f)
  display a := CategoryTheory.Equivalence.refl (C := (D.nativePullbacks S).Models M a)
  restrict _ := Iso.refl _

/-- Interpret the original copying variables in the coherent native action. -/
abbrev mode := (D.toReferencedAction S M).primitiveMode

/-- Complete the same original variables using the independent whole-model
reference maps at both endpoints. -/
def rawValues {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (H : (D.mode S M).Symbols f A B) : (D.nativeCarriers S).Raw f A B :=
  let E := D.toReferencedAction S M
  complete ((E.coordinates a).fixedValue A ((referencedPullback (E.comparison f) M).obj B)) H.val

/-- Completion retains each of the independent variable maps supplied in the original equations. -/
theorem rawValues_variable {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (H : (D.mode S M).Symbols f A B) (s : VariableSort ((D.toReferencedAction S M).name a)) :
    D.rawValues S M f A B H s.val = H.val s :=
  complete_variable _ _ s

private theorem displayHom_apply {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (x : A ⟶ ((D.nativePullbacks S).refPull M f).obj B) :
    (D.toReferencedAction S M).displayHomEquiv f A B x = x :=
  Category.comp_id x

/-- Evaluation in the native action reads exactly the completed original H
on every carrier, with both references and the written target unchanged. -/
theorem evaluate_component {a b : J} (f : a ⟶ b)
    (A : theoryFiber (D.nativeSemantics S M) a) (B : theoryFiber (D.nativeSemantics S M) b)
    (H : (D.mode S M).Symbols f A B) (s : (D.nativeCarriers S).SortType a) :
    (D.nativeCarriers S).component f (B := B) ((D.mode S M).evaluate f A B H) s =
      D.rawValues S M f A B H s := by
  let E := D.toReferencedAction S M
  let i := E.representative f
  let c := E.comparison f
  let d := E.coordinates a
  have eval : (D.mode S M).evaluate f A B H = referencedHomEquiv i d c A B H := by
    apply (E.displayHomEquiv f A B).injective
    change (E.displayHomEquiv f A B) ((E.displayHomEquiv f A B).symm
      (referencedHomEquiv i d c A B H)) = (E.displayHomEquiv f A B) (referencedHomEquiv i d c A B H)
    rw [Equiv.apply_symm_apply, D.displayHom_apply]
  rw [eval]
  change (modelCarriers (D.theory.obj a) S).map (referencedHomEquiv i d c A B H).val s ≫
    eqToHom (rfl : (modelCarriers (D.theory.obj b) S).obj B.endpoint (i.onSort s) = _) = _
  rw [eqToHom_refl, Category.comp_id]
  exact congrFun (OriginalPartII.evaluate_components d c (referencedEquations i d c)
    (referencedEquations_hasPreservingMaps i d c) A B H) s

/-- The groupoid of two-endpoint comparisons of the original six equations
recovers the actual native mixed change groupoid. -/
def equivalence :
    (D.mode S M).Comparisons ≌ ChangeGroupoid (TotalCategory (D.nativeSemantics S M)) :=
  (D.toReferencedAction S M).equivalence

/-- Read the identity symbols from the unit of the actual native action. -/
def unit (a : J) (A : theoryFiber (D.nativeSemantics S M) a) : (D.mode S M).Symbols (𝟙 a) A A :=
  (D.mode S M).recover (𝟙 a) A A (((D.nativeSemantics S M).mapId (.mk (Opposite.op a))).inv.toNatTrans.app A)

/-- Reading the native unit gives the original identity carrier map. -/
theorem unit_component (a : J) (A : theoryFiber (D.nativeSemantics S M) a) (s : (D.nativeCarriers S).SortType a) :
    D.rawValues S M (𝟙 a) A A (D.unit S M a A) s =
      eqToHom (congrArg ((modelCarriers (D.theory.obj a) S).obj A.endpoint)
        (D.representative_id_sort a s).symm) := by
  rw [← D.evaluate_component, unit, PrimitiveTheoryMode.evaluate_recover]
  exact (D.nativeCarriers S).unit_component a A s

/-- The original symbols read the actual native composite as the composition
of the same raw component maps, with the required sort transport. -/
theorem comp_component {A B E : TotalCategory (D.nativeSemantics S M)}
    (f : A.base ⟶ B.base) (g : B.base ⟶ E.base)
    (H : (D.mode S M).Symbols f A.fiber B.fiber) (K : (D.mode S M).Symbols g B.fiber E.fiber)
    (s : (D.nativeCarriers S).SortType A.base) :
    D.rawValues S M (f ≫ g) A.fiber E.fiber ((D.mode S M).comp (A := A) (B := B) (C := E) f g H K) s =
      (D.nativeCarriers S).composeRaw f g (D.rawValues S M f A.fiber B.fiber H)
        (D.rawValues S M g B.fiber E.fiber K) s := by
  rw [← D.evaluate_component, PrimitiveTheoryMode.comp, PrimitiveTheoryMode.evaluate_recover]
  have components := (D.nativeCarriers S).component_comp (M := M) f g
    (A := A.fiber) (B := B.fiber) (E := E.fiber)
    ((D.mode S M).evaluate f A.fiber B.fiber H)
    ((D.mode S M).evaluate g B.fiber E.fiber K) s
  simpa only [NativeTheoryPullbacks.CarrierAction.composeRaw, D.evaluate_component] using components

/-- A mixed comparison is a theory equation and an equation between the
same raw composites for the four original symbolic edges. -/
theorem indexedSquare_iff {A B A' B' : TotalCategory (D.nativeSemantics S M)}
    (f : A.base ⟶ B.base) (g : A'.base ⟶ B'.base)
    (l : A.base ⟶ A'.base) (r : B.base ⟶ B'.base)
    (H : (D.mode S M).Symbols f A.fiber B.fiber) (K : (D.mode S M).Symbols g A'.fiber B'.fiber)
    (L : (D.mode S M).Symbols l A.fiber A'.fiber) (R : (D.mode S M).Symbols r B.fiber B'.fiber) :
    (D.mode S M).arrow ⟨A, B, f, H⟩ ≫ (D.mode S M).arrow ⟨B, B', r, R⟩ =
      (D.mode S M).arrow ⟨A, A', l, L⟩ ≫ (D.mode S M).arrow ⟨A', B', g, K⟩ ↔
    ∃ same : f ≫ r = l ≫ g, ∀ s,
      (D.nativeCarriers S).composeRaw f r (D.rawValues S M f A.fiber B.fiber H)
        (D.rawValues S M r B.fiber B'.fiber R) s =
      (D.nativeCarriers S).composeRaw l g (D.rawValues S M l A.fiber A'.fiber L)
        (D.rawValues S M g A'.fiber B'.fiber K) s ≫
          eqToHom (congrArg (fun p => ((D.nativeCarriers S).carriers B'.base).obj B'.fiber.endpoint
            ((D.nativeCarriers S).onSort p s)) same.symm) := by
  simpa only [PrimitiveTheoryMode.arrow, NativeTheoryPullbacks.CarrierAction.composeRaw, D.evaluate_component] using
    (D.nativeCarriers S).square_iff ((D.mode S M).arrow ⟨A, B, f, H⟩)
      ((D.mode S M).arrow ⟨A', B', g, K⟩) ((D.mode S M).arrow ⟨A, A', l, L⟩)
      ((D.mode S M).arrow ⟨B, B', r, R⟩)

/-- Independent forward and inverse endpoint symbols satisfy the raw theory
and carrier tests for a comparison of two original symbolic changes. -/
def RawComparison {x y : (D.mode S M).Object}
    (a : (D.mode S M).EndpointComparison x.source y.source)
    (b : (D.mode S M).EndpointComparison x.target y.target) : Prop :=
  ∃ same : x.interpretation ≫ b.theory.hom = a.theory.hom ≫ y.interpretation, ∀ s,
    (D.nativeCarriers S).composeRaw x.interpretation b.theory.hom
      (D.rawValues S M x.interpretation x.source.fiber x.target.fiber x.symbols)
      (D.rawValues S M b.theory.hom x.target.fiber y.target.fiber b.forward) s =
    (D.nativeCarriers S).composeRaw a.theory.hom y.interpretation
      (D.rawValues S M a.theory.hom x.source.fiber y.source.fiber a.forward)
      (D.rawValues S M y.interpretation y.source.fiber y.target.fiber y.symbols) s ≫
      eqToHom (congrArg (fun p => ((D.nativeCarriers S).carriers y.target.base).obj y.target.fiber.endpoint
        ((D.nativeCarriers S).onSort p s)) same.symm)

private theorem rawComparison_iff (x y : (D.mode S M).Comparisons)
    (a : (D.mode S M).EndpointComparison x.source y.source)
    (b : (D.mode S M).EndpointComparison x.target y.target) :
    (D.mode S M).arrow x ≫ ((D.mode S M).endpointIso b).hom =
      ((D.mode S M).endpointIso a).hom ≫ (D.mode S M).arrow y ↔
      D.RawComparison S M (x := x) (y := y) a b :=
  D.indexedSquare_iff S M x.interpretation y.interpretation a.theory.hom b.theory.hom
    x.symbols y.symbols a.forward b.forward

/-- Inverting the two endpoint comparisons gives the reverse raw square
on their original backward symbols. -/
theorem RawComparison.backward {x y : (D.mode S M).Comparisons}
    (a : (D.mode S M).EndpointComparison x.source y.source)
    (b : (D.mode S M).EndpointComparison x.target y.target)
    (square : D.RawComparison S M (x := x) (y := y) a b) :
    ∃ same : y.interpretation ≫ b.theory.inv = a.theory.inv ≫ x.interpretation, ∀ s,
      (D.nativeCarriers S).composeRaw y.interpretation b.theory.inv
        (D.rawValues S M y.interpretation y.source.fiber y.target.fiber y.symbols)
        (D.rawValues S M b.theory.inv y.target.fiber x.target.fiber b.backward) s =
      (D.nativeCarriers S).composeRaw a.theory.inv x.interpretation
        (D.rawValues S M a.theory.inv y.source.fiber x.source.fiber a.backward)
        (D.rawValues S M x.interpretation x.source.fiber x.target.fiber x.symbols) s ≫
        eqToHom (congrArg (fun p => ((D.nativeCarriers S).carriers x.target.base).obj x.target.fiber.endpoint
          ((D.nativeCarriers S).onSort p s)) same.symm) := by
  let P := D.mode S M
  let i := P.endpointIso a
  let j := P.endpointIso b
  have forward : P.arrow x ≫ j.hom = i.hom ≫ P.arrow y :=
    (D.rawComparison_iff S M x y a b).mpr square
  have backward : P.arrow y ≫ j.inv = i.inv ≫ P.arrow x := by
    calc
      P.arrow y ≫ j.inv = 𝟙 _ ≫ (P.arrow y ≫ j.inv) := (Category.id_comp _).symm
      _ = (i.inv ≫ i.hom) ≫ (P.arrow y ≫ j.inv) := by rw [Iso.inv_hom_id]
      _ = i.inv ≫ (i.hom ≫ P.arrow y) ≫ j.inv := by simp only [Category.assoc]
      _ = i.inv ≫ (P.arrow x ≫ j.hom) ≫ j.inv := by rw [forward]
      _ = i.inv ≫ P.arrow x := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (D.indexedSquare_iff S M y.interpretation x.interpretation a.theory.inv b.theory.inv
    y.symbols x.symbols a.backward b.backward).mp backward

/-- Read and reconstruct every mixed comparison from the two endpoint
symbol pairs and the raw theory and carrier equations. -/
def rawComparisonHomEquiv (x y : (D.mode S M).Comparisons) :
    {ab : (D.mode S M).EndpointComparison x.source y.source ×
      (D.mode S M).EndpointComparison x.target y.target //
      D.RawComparison S M (x := x) (y := y) ab.1 ab.2} ≃ (x ⟶ y) := by
  let P := D.mode S M
  let e : {ab : P.EndpointComparison x.source y.source × P.EndpointComparison x.target y.target //
      D.RawComparison S M (x := x) (y := y) ab.1 ab.2} ≃ P.Square x y :=
    { toFun := fun ab => by
        have sq := (P.comparison_iff x y _ _).mp ((D.rawComparison_iff S M x y _ _).mpr ab.property)
        exact ⟨ab.val.1, ab.val.2, sq.choose, sq.choose_spec⟩
      invFun := fun sq => ⟨(sq.left, sq.right), (D.rawComparison_iff S M x y _ _).mp
        ((P.comparison_iff x y _ _).mpr ⟨sq.theory, sq.state⟩)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun sq => by
        cases sq
        rfl }
  exact e.trans (P.squareEquiv x y)

end FixedTheoryInclusions
end SHIGURE.SemanticChanges.CopyingPrograms
