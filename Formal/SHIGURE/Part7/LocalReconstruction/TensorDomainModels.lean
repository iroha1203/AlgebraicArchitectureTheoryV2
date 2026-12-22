import Formal.SHIGURE.Part2.Tensor.DomainLaws
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingLaws
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainCategory
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphExpressions

/-! # Written tensor equations in the presence of submodule domains

## Implementation notes

Theorem 22.2a(1) asks for all the primitive evaluations at one coefficient.
The written expressions of Part 2 refer to the total operations and quantities,
while the submodule and partial observations are tested separately. Testing
an extension of each partial value to the whole tensor could exclude legitimate
models or introduce choices. At a fixed ring even an unsplit domain is allowed.
-/

noncomputable section
universe u

universe v

namespace SHIGURE.Reconstruction.ReadingFunctor

open CategoryTheory

variable {L C : Type u} [Category.{v} L] [Category.{v} C]
    {A : L ⥤ C} {P : ObjectProperty L} {Q : ObjectProperty C}
    (tests : ∀ X, P X ↔ Q (A.obj X))
    (N : C → L) (recover : ∀ X, A.obj (N X) = X)
    (a : A.FullyFaithful) (back : ∀ X, N (A.obj X) = X)

/-- The forward functor keeps the supplied reading on the underlying object.
Use the generic computation before instantiating the dependent tensor tables. -/
theorem restrictIso_hom_obj (X : Q.FullSubcategory) :
    (((restrictIso tests N recover a back).hom.toFunctor).obj X).obj = N X.obj := rfl

/-- Restricting the comparison preserves the original assembly on the left
of the inverse law. -/
theorem restrictIso_assembly_reading :
    restrict tests ⋙ (restrictIso tests N recover a back).hom.toFunctor = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (restrictIso tests N recover a back).inv_hom_id

end SHIGURE.Reconstruction.ReadingFunctor

namespace SHIGURE.Reconstruction.TensorDomains

open CategoryTheory

variable {σ : Signature.{u}}

/-- Evaluation of any Part 2 tensor expression agrees with the actual diagram,
including on inputs that are sums of pure tensors. -/
theorem Object.evaluate_eq {R : Type u} [CommRing R] (A : Object R σ) {X Y : TensorShape σ.SortType}
    (e : TensorExpression R σ X Y) :
    A.ordinary.evaluate e = e.eval A.assemble.toTensorStructure :=
  A.ordinary.evaluate_eq e

variable {k : Type u} [CommRing k] {L : Type u}

namespace Equations

variable (laws : L → TensorLaw k σ) (R : Type u) [CommRing R] [Algebra k R]

/-- The joint local test for every named equation after scalar interpretation. -/
def conditions : ObjectProperty (Object R σ) := fun A =>
  ∀ l, A.ordinary.Satisfies ((laws l).mapScalars (algebraMap k R))

/-- Keep all graph comparisons among the independently tested tables. -/
abbrev Models := (conditions laws R).FullSubcategory

/-- Native interpretation of the same equations in the Part 2 Law category. -/
private abbrev native : ObjectProperty (TensorDomainStructure.Diagrams R σ) := fun A =>
  ∀ l, ((laws l).mapScalars (algebraMap k R)).holds A.toTensorStructure

/-- Each local Law is preserved and reflected by assembly. -/
theorem conditions_iff (A : Object R σ) :
    conditions laws R A ↔
      ∀ l, ((laws l).mapScalars (algebraMap k R)).holds A.assemble.toTensorStructure :=
  forall_congr' fun l => A.ordinary.satisfies_iff ((laws l).mapScalars (algebraMap k R))

/-- Even on the same diagram, equating the tensor unit's identity with zero
fails at one whereas reflexivity holds on every input. -/
theorem condition_tests [Nontrivial R] (A : Object R σ) :
    conditions (k := R) (σ := σ) (fun _ : PUnit.{u+1} => ⟨.unit, .unit, .id _, .id _⟩) R A ∧
      ¬ conditions (k := R) (σ := σ) (fun _ : PUnit.{u+1} => ⟨.unit, .unit, .id _, .zero _ _⟩) R A := by
  have good : native (k := R) (σ := σ) (fun _ : PUnit.{u+1} =>
      ⟨.unit, .unit, .id _, .id _⟩) R A.assemble := fun _ => rfl
  have bad : ¬ native (k := R) (σ := σ) (fun _ : PUnit.{u+1} =>
      ⟨.unit, .unit, .id _, .zero _ _⟩) R A.assemble := by
    intro h
    exact (one_ne_zero : (1 : R) ≠ 0) (DFunLike.congr_fun (h PUnit.unit) (1 : R))
  exact ⟨(conditions_iff _ R A).mpr good, fun h => bad ((conditions_iff _ R A).mp h)⟩

/-- The actual diagram of an accepted table satisfies all the specified Laws. -/
def assembly : Models laws R ⥤ TensorDomainStructure.EquationModels R laws :=
  ReadingFunctor.restrict (A := Object.assembly R σ) (P := conditions laws R) (Q := native laws R)
    (conditions_iff laws R)

/-- Recover all comparisons of Law models through Part 2's linear-arrow
correspondence, with no condition on the kernel of a carrier map. -/
def homEquiv (A B : Models laws R) :
    (A ⟶ B) ≃ ((assembly laws R).obj A ⟶ (assembly laws R).obj B) :=
  (show (A ⟶ B) ≃ (A.obj ⟶ B.obj) from
    ⟨fun f => f.hom, ObjectProperty.homMk, fun _ => rfl, fun _ => rfl⟩).trans
      ((Object.linearEquiv A.obj B.obj).trans
        (TensorDomainStructure.equationModelHomEquiv laws
          ((assembly laws R).obj A) ((assembly laws R).obj B)).symm)

/-- The linear-arrow correspondence is the map of the assembly functor. -/
theorem homEquiv_apply {A B : Models laws R} (f : A ⟶ B) :
    homEquiv laws R A B f = (assembly laws R).map f := rfl

/-- Theorem 22.2a(1) for any family of written tensor equations and all
submodule diagrams at a fixed coefficient algebra. -/
def modelIso :
    Cat.of (TensorDomainStructure.EquationModels R laws) ≅ Cat.of (Models laws R) :=
  ReadingFunctor.restrictIso (A := Object.assembly R σ) (P := conditions laws R)
    (Q := native laws R) (conditions_iff laws R) Object.read Object.assemble_read
    (Object.fullyFaithful R σ) Object.read_assemble

/-- Record the native equation model on each primitive graph. -/
def reading : TensorDomainStructure.EquationModels R laws ⥤ Models laws R :=
  (modelIso laws R).hom.toFunctor

/-- Reading a model uses precisely the relations, domains and values of its diagram. -/
theorem reading_obj (X : TensorDomainStructure.EquationModels R laws) :
    ((reading laws R).obj X).obj = Object.read X.obj :=
  ReadingFunctor.restrictIso_hom_obj (A := Object.assembly R σ) (P := conditions laws R)
    (Q := native laws R) (conditions_iff laws R) Object.read Object.assemble_read
    (Object.fullyFaithful R σ) Object.read_assemble X

/-- Native Law models and their full comparisons return unchanged. -/
theorem reading_assembly : reading laws R ⋙ assembly laws R = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso laws R).hom_inv_id

/-- Local Law models and their full comparison graphs return unchanged. -/
theorem assembly_reading : assembly laws R ⋙ reading laws R = 𝟭 _ :=
  ReadingFunctor.restrictIso_assembly_reading (A := Object.assembly R σ) (P := conditions laws R)
    (Q := native laws R) (conditions_iff laws R) Object.read Object.assemble_read
    (Object.fullyFaithful R σ) Object.read_assemble

end Equations

end SHIGURE.Reconstruction.TensorDomains
