import Formal.SHIGURE.Part3.SemanticChanges.OriginalTensorTypedReadout
import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorDomainFamily
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIIReferencedReadout

/-!
# Referenced comparison readout for the original typed tensor programs

The two endpoints satisfy the specified-domain Laws at the same coefficient
algebra. The six equations use the original tensor programs with scalars
extended to those coefficients. Reading and comparing variable assignments
uses the actual Part II model pullback on all compatible linear families.
-/

open CategoryTheory

universe u w z j jh o

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TypedOriginal

open CanonicalPrimitive OriginalPartII

variable {k : Type u} [CommRing k]

/-- Read the linear carrier maps of every specified-domain Law-model morphism. -/
def modelCarriers (E : Specified.Presentation k) (R₀ : CommAlgCat.{u} k) :
    Specified.Models E R₀ ⥤ (E.signature.SortType → ModuleCat.{u} R₀) where
  obj A := A.obj.carrier
  map f := f.hom.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance (E : Specified.Presentation k) (R₀ : CommAlgCat.{u} k) :
    (modelCarriers E R₀).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Subtype.ext h)

variable {E T : Specified.Presentation k} {R₀ : CommAlgCat.{u} k}

/-- Scalar extension supplies the original program at the chosen coefficients. -/
abbrev program (i : Specified.Interpretation E T) (R₀ : CommAlgCat.{u} k) :=
  i.substitution.mapScalars (algebraMap k R₀)

/-- The native tensor functor reindexes the actual linear components. -/
theorem pullback_carrier_map (i : Specified.Interpretation E T) {B B' : Specified.Models T R₀}
    (b : B ⟶ B') (s : E.signature.SortType) :
    (modelCarriers E R₀).map ((Specified.pullback i R₀).map b) s =
      (modelCarriers T R₀).map b ((program i R₀).onSort s) :=
  rfl

/-- An injective native interpretation of the fixed theory supplies the
carrier coordinates of its actual whole-model reduct. -/
def fixedCoordinatesOfPullback {U : Specified.Presentation k} (i : Specified.Interpretation U E)
    (inj : Function.Injective (program i R₀).onSort) :
    FixedCoordinates (modelCarriers E R₀) (Specified.pullback i R₀) (program i R₀).onSort where
  names_injective := inj
  fixedCarriers := modelCarriers U R₀
  faithful := inferInstance
  retains := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro A B f n
    simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using pullback_carrier_map i f n

section Fixed

variable {K : Type w} [Category.{z} K] {M : K} {Name : Type u}
variable {L : Specified.Models E R₀ ⥤ K} {R : Specified.Models T R₀ ⥤ K}
variable {name : Name → E.signature.SortType}
variable (i : Specified.Interpretation E T)
variable (D : FixedCoordinates (modelCarriers E R₀) L name)
variable (c : Specified.pullback i R₀ ⋙ L ≅ R)

/-- The six original tensor equations on independent variable assignments.
At each named sort the two whole-model reference maps determine the value. -/
def referencedEquations : Equations (carriers := modelCarriers E R₀) (name := name)
    (L := L) (R := R) (P := Specified.pullback i R₀) M :=
  fun A B H =>
    let fixed := D.fixedValue A ((referencedPullback c M).obj B)
    (stages (program i R₀) B.endpoint.obj).SixEquations
      (primitiveAt (TensorDomainStructure.rule R₀ E.signature) A.endpoint.obj)
      (complete fixed H) name fixed

/-- Construct the Law-model map from the original six equations and read
the equations of any such model map. The carrier family is unchanged. -/
theorem referencedEquations_hasPreservingMaps :
    HasPreservingMaps (D := D) (c := c) (referencedEquations (M := M) i D c) := by
  intro A B H
  let fixed := D.fixedValue A ((referencedPullback c M).obj B)
  have stage := sixEquations_iff_preserves (program i R₀) B.endpoint.obj A.endpoint.obj
    (complete fixed H) name fixed (complete_named D.names_injective fixed H)
  change _ ↔ ∃ f : A.endpoint ⟶ (Specified.pullback i R₀).obj B.endpoint,
    (modelCarriers E R₀).map f = complete fixed H
  constructor
  · intro equations
    exact ⟨ObjectProperty.homMk ⟨complete fixed H, stage.mp equations⟩, rfl⟩
  · rintro ⟨f, hf⟩
    apply stage.mpr
    rw [← hf]
    exact f.hom.property

/-- All allowable tensor Law-model maps, with the independent reference
coordinates at the two endpoints. -/
def referencedHomEquiv (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M) :
    Symbols (referencedEquations i D c) A B ≃ (A ⟶ (referencedPullback c M).obj B) :=
  strictHomEquiv D c (referencedEquations i D c)
    (referencedEquations_hasPreservingMaps i D c) A B

/-- Evaluation of the original tensor equations returns the given linear
map at every independent source sort. -/
theorem referencedHomEquiv_variable (A : ReferencedPrimitiveModel L M) (B : ReferencedPrimitiveModel R M)
    (H : Symbols (referencedEquations i D c) A B) (s : VariableSort name) :
    ((referencedHomEquiv i D c A B H).val.hom.val s.val) = H.val s :=
  evaluate_variable D c (referencedEquations i D c)
    (referencedEquations_hasPreservingMaps i D c) A B H s

/-- Compare both endpoints using just the raw variable components of the
original tensor equations. -/
def referencedComparisonHomEquiv {A A' : ReferencedPrimitiveModel L M}
    {B B' : ReferencedPrimitiveModel R M}
    (H : Symbols (referencedEquations i D c) A B) (H' : Symbols (referencedEquations i D c) A' B') :
    {p : (A ≅ A') × (B ≅ B') // ∀ s : VariableSort name,
      p.1.hom.val.hom.val s.val ≫ H'.val s = H.val s ≫ p.2.hom.val.hom.val ((program i R₀).onSort s.val)} ≃
      ((⟨⟨A, B, referencedHomEquiv i D c A B H⟩⟩ :
        Core (Comma (𝟭 (ReferencedPrimitiveModel L M)) (referencedPullback c M))) ⟶
        ⟨⟨A', B', referencedHomEquiv i D c A' B' H'⟩⟩) :=
  comparisonHomEquiv D c (referencedEquations i D c)
    (referencedEquations_hasPreservingMaps i D c) H H'

/-- The groupoid of original symbolic comparisons at a fixed tensor interpretation. -/
abbrev ReferencedComparisons (M : K) :=
  Comparisons D c (referencedEquations (M := M) i D c) (referencedEquations_hasPreservingMaps i D c)

/-- The whole comparison groupoid is read in the actual referenced tensor
model categories, with exactly the independent endpoints of the equations. -/
def referencedEquivalence (M : K) :
    ReferencedComparisons i D c M ≌
      Core (Comma (𝟭 (ReferencedPrimitiveModel L M)) (referencedPullback c M)) :=
  let eqs := referencedEquations (M := M) i D c
  let ok := referencedEquations_hasPreservingMaps (M := M) i D c
  letI := readout_isEquivalence D c eqs ok
  (readout D c eqs ok).asEquivalence

end Fixed

section Indexed

variable {R₀ : CommAlgCat.{u} k}
variable {J : Type j} [Category.{jh} J] {K : Type w} [Category.{z} K]
variable {F : TheorySemantics.{j,jh,o,u} J}

/-- A coherent referenced tensor action as in Setting 7.1. The theory
functor selects the allowed theories and arrows. Each selected arrow uses
its quotient representative in the native Part II model pullback. -/
structure ReferencedAction (R₀ : CommAlgCat.{u} k) (M : K)
    (F : TheorySemantics.{j,jh,o,u} J) where
  /-- The allowed theories and their actual Part II interpretation indices. -/
  theory : J ⥤ (Specified.Presentation k)
  /-- Retain the whole shared model at each theory. -/
  reduct (a : J) : Specified.Models (theory.obj a) R₀ ⥤ K
  /-- Names for the retained sorts and their actual action in the reduct. -/
  Name : Type u
  name (a : J) : (Name → (theory.obj a).signature.SortType)
  coordinates (a : J) : FixedCoordinates (modelCarriers (theory.obj a) R₀) (reduct a) (name a)
  /-- The comparison of the two actual retained-model functors. -/
  comparison {a b : J} (f : a ⟶ b) :
    Specified.pullback (theory.map f).out R₀ ⋙ reduct a ≅ reduct b
  /-- Display the given fibers as the actual referenced Law models. -/
  display (a : J) : theoryFiber F a ≌ ReferencedPrimitiveModel (reduct a) M
  /-- The given coherent restriction is the referenced native pullback. -/
  restrict {a b : J} (f : a ⟶ b) :
    theoryRestriction F f ⋙ (display a).functor ≅
      (display b).functor ⋙ referencedPullback (comparison f) M

namespace ReferencedAction

variable {M : K} (D : ReferencedAction R₀ M F)

/-- The chosen native programs represent the very arrow selected by the
theory functor at this index. -/
abbrev representative {a b : J} (f : a ⟶ b) :
    Specified.Interpretation (D.theory.obj a) (D.theory.obj b) :=
  (D.theory.map f).out

/-- The representative comes from the quotient index of the actual action. -/
theorem represents {a b : J} (f : a ⟶ b) :
    (D.representative f).arrow = D.theory.map f :=
  Quotient.out_eq _

/-- Transport the actual indexed Hom to the literal referenced pullback. -/
def displayHomEquiv {a b : J} (f : a ⟶ b) (A : theoryFiber F a) (B : theoryFiber F b) :
    (A ⟶ (theoryRestriction F f).obj B) ≃
      ((D.display a).functor.obj A ⟶
        (referencedPullback (D.comparison f) M).obj ((D.display b).functor.obj B)) :=
  (D.display a).fullyFaithfulFunctor.homEquiv.trans ((D.restrict f).app B).homToEquiv

/-- The original variables and equations at every index of the chosen action. -/
abbrev IndexedSymbols {a b : J} (f : a ⟶ b) (A : theoryFiber F a) (B : theoryFiber F b) :=
  Symbols (referencedEquations (D.representative f) (D.coordinates a) (D.comparison f))
    ((D.display a).functor.obj A) ((D.display b).functor.obj B)

/-- The same fixed Hom equivalence evaluates the indexed symbols. -/
def homEquiv {a b : J} (f : a ⟶ b) (A : theoryFiber F a) (B : theoryFiber F b) :
    D.IndexedSymbols f A B ≃ (A ⟶ (theoryRestriction F f).obj B) :=
  (referencedHomEquiv (D.representative f) (D.coordinates a) (D.comparison f)
    ((D.display a).functor.obj A) ((D.display b).functor.obj B)).trans (D.displayHomEquiv f A B).symm

/-- The actual indexed interpretation of the original tensor programs. -/
def primitiveMode : PrimitiveTheoryMode F where
  Symbols {a b} f A B := D.IndexedSymbols (a := a) (b := b) f A B
  evaluate {a b} f A B H := (D.homEquiv (a := a) (b := b) f A B).toFun H
  recover {a b} f A B h := (D.homEquiv (a := a) (b := b) f A B).invFun h
  evaluate_recover {a b} f A B h := (D.homEquiv (a := a) (b := b) f A B).apply_symm_apply h
  recover_evaluate {a b} f A B H := (D.homEquiv (a := a) (b := b) f A B).symm_apply_apply H

/-- The indexed readout retains the same independent raw carrier maps as
the fixed interpretation at this base arrow. -/
theorem evaluate_variable {a b : J} (f : a ⟶ b) (A : theoryFiber F a) (B : theoryFiber F b)
    (H : D.IndexedSymbols f A B) (s : VariableSort (D.name a)) :
    ((D.displayHomEquiv f A B) (D.primitiveMode.evaluate f A B H)).val.hom.val s.val = H.val s := by
  change ((D.displayHomEquiv f A B) ((D.displayHomEquiv f A B).symm
    (referencedHomEquiv (D.representative f) (D.coordinates a) (D.comparison f)
      ((D.display a).functor.obj A) ((D.display b).functor.obj B) H))).val.hom.val s.val = _
  rw [Equiv.apply_symm_apply]
  exact referencedHomEquiv_variable _ _ _ _ _ H s

/-- The two indexed endpoint isomorphisms and the actual theory and state
equations determine every comparison of interpreted objects. -/
def indexedComparisonHomEquiv (x y : D.primitiveMode.Comparisons) :
    D.primitiveMode.Square x y ≃ (x ⟶ y) :=
  D.primitiveMode.squareEquiv x y

/-- The original tensor comparisons present the whole mixed change groupoid,
including theory-changing comparisons at both endpoints. -/
def equivalence : D.primitiveMode.Comparisons ≌ ChangeGroupoid (TotalCategory F) :=
  letI := D.primitiveMode.readout_isEquivalence
  D.primitiveMode.readout.asEquivalence

end ReferencedAction
end Indexed

end SHIGURE.SemanticChanges.TensorTheory.TypedOriginal
