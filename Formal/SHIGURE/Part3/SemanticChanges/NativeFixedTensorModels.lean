import Formal.SHIGURE.Part3.SemanticChanges.TensorPrimitiveModelMaps
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # Fixed native tensor reducts as actual categorical fibers

Shared primitive data are fixed by equality of the entire native reduct.
Mathlib's existing fiber category keeps exactly the native maps inducing
the identity on that reduct. This retains both the native model objects
and the fixed-sort condition without introducing another category law.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
  (p : C ⥤ D) {d : D}

/-- A native map induces the transported identity on the common whole reduct. -/
def Fixes (A B : p.Fiber d) (h : A.val ⟶ B.val) : Prop :=
  p.map h ≫ eqToHom B.property = eqToHom A.property

/-- The raw identity equation is exactly the existing categorical fiber condition. -/
theorem fixes_iff (A B : p.Fiber d) (h : A.val ⟶ B.val) :
    Fixes p A B h ↔ p.IsHomLift (𝟙 d) h := by
  constructor
  · intro hfix
    exact IsHomLift.of_commsq p (𝟙 d) h A.property B.property (by
      simpa only [Category.comp_id] using hfix)
  · intro hfix
    letI := hfix
    have mapped := IsHomLift.fac' p (𝟙 d) h
    change p.map h ≫ eqToHom B.property = eqToHom A.property
    rw [mapped]
    simp only [eqToHom_trans, Category.id_comp]

/-- All maps fixing the whole reduct are precisely all morphisms of its actual fiber. -/
def homEquiv (A B : p.Fiber d) :
    (A ⟶ B) ≃ {h : A.val ⟶ B.val // Fixes p A B h} where
  toFun f := ⟨f.val, (fixes_iff p A B f.val).2 f.property⟩
  invFun h := ⟨h.val, (fixes_iff p A B h.val).1 h.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Recovering a fiber morphism preserves the entire original native morphism. -/
@[simp] theorem homEquiv_val (A B : p.Fiber d) (h : A ⟶ B) :
    (homEquiv p A B h).val = h.val := rfl

end SHIGURE.SemanticChanges.NativeFixedReduct

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory TensorRealization

variable {k : Type u} [CommRing k] {P : Presentation k}

/-- The actual native named reduct of a tensor Law model. -/
def fixedReduct {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) : Models P R ⥤ TensorStructure R S :=
  (modelsProperty P R).ι ⋙ pullback (Substitution.ofNames (k := R) names.val)

/-- Native models with the specified whole shared tensor structure. -/
abbrev FixedModels {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) (data : TensorStructure R S) :=
  (fixedReduct names R).Fiber data

/-- The native reduct retains exactly the original carrier at each fixed sort. -/
@[simp] theorem fixedReduct_carrier {S : Signature.{u}}
    (names : Subsignature S P.signature) (R : CommAlgCat.{u} k) (A : Models P R) (s) :
    ((fixedReduct names R).obj A).carrier s = A.obj.carrier (names.val.onSort s) := rfl

/-- Native linear maps are unchanged on the original fixed carrier component. -/
@[simp] theorem fixedReduct_map_onSort {S : Signature.{u}}
    (names : Subsignature S P.signature) (R : CommAlgCat.{u} k)
    {A B : Models P R} (h : A ⟶ B) (s) :
    ((fixedReduct names R).map h).onSort s = h.hom.onSort (names.val.onSort s) := rfl

/-- The entire fixed tensor reduct, including all its primitive operations, is retained. -/
theorem fixedModels_reduct {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) (data : TensorStructure R S) (A : FixedModels names R data) :
    (fixedReduct names R).obj A.val = data := A.property

namespace Specified

variable {P : Presentation k}

/-- Name restriction carries the original specified relation and partial names and arities. -/
def fixedNamesSubstitution {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) : SpecifiedDomainSubstitution R S P.signature where
  toSubstitution := Substitution.ofNames names.val
  relation := names.val.onRel
  partialOp := names.val.onPartial
  relationInputs := names.val.relInputs
  partialInputs p := congrArg Arity.inputs (names.val.partialArity p)
  partialOutput p := congrArg Arity.output (names.val.partialArity p)

/-- The native named reduct keeps whole relation submodules, domains and value maps. -/
def fixedReduct {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) : Models P R ⥤ TensorDomainStructure.Diagrams R S :=
  (modelProperty P R).ι ⋙ domainPullback (fixedNamesSubstitution names R)

/-- Native specified-domain models with an actual fixed whole primitive reduct. -/
abbrev FixedModels {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R S) :=
  (fixedReduct names R).Fiber data

/-- Each retained fixed carrier is the original native carrier at its named sort. -/
@[simp] theorem fixedReduct_carrier {S : Signature.{u}}
    (names : Subsignature S P.signature) (R : CommAlgCat.{u} k) (A : Models P R) (s) :
    ((fixedReduct names R).obj A).carrier s = A.obj.carrier (names.val.onSort s) := rfl

/-- Every fixed native carrier map is the original map at the named sort. -/
@[simp] theorem fixedReduct_map_onSort {S : Signature.{u}}
    (names : Subsignature S P.signature) (R : CommAlgCat.{u} k)
    {A B : Models P R} (h : A ⟶ B) (s) :
    (((fixedReduct names R).map h).val s).hom = (h.hom.val (names.val.onSort s)).hom := rfl

/-- Fixing the reduct preserves its complete relation, domain and partial-value data. -/
theorem fixedModels_reduct {S : Signature.{u}} (names : Subsignature S P.signature)
    (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R S)
    (A : FixedModels names R data) : (fixedReduct names R).obj A.val = data := A.property

end Specified
end SHIGURE.SemanticChanges.TensorTheory
