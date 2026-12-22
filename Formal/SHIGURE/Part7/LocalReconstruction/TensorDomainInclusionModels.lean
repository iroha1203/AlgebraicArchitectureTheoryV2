import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainInclusion
import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainFunctors

/-! # Affine models with both equations and inclusions in Theorem 22.2a(1)

## Implementation notes

Use the Part 2 diagram and its ordinary tensor equations together with
an arbitrary family of the inclusion clauses of Setting 10.1. A mode
selects which diagrams must split, independently of the Law indices.
Both restrictions are full: a morphism may enlarge a relation or a
domain. The comparison of Hom sets uses the graph construction on all
sorts, including the comparisons that collapse points.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Inclusions

open CategoryTheory TensorRealization TensorDomainStructure Extension

/-- Where to impose the extra condition for changing coefficients. -/
inductive Mode where
  /-- Keep all diagrams and require flatness at the coefficient map. -/
  | flat
  /-- Keep diagrams with split inclusions and allow all coefficient maps. -/
  | split

/-- Both kinds of written Law on a common signature. -/
structure Laws (k : Type u) (σ : Signature.{u}) where
  /-- Index of ordinary tensor identities. -/
  Equation : Type u
  /-- The tensor expression pair at each index. -/
  equation : Equation → TensorLaw k σ
  /-- Index of inclusions, independent of the number of identities. -/
  Inclusion : Type u
  /-- The two typed declarations compared at each index. -/
  inclusion : Inclusion → DomainLaws.Clause σ

variable {k : Type u} [CommRing k] {σ : Signature.{u}} (P : Laws k σ) (m : Mode)
  (R : Type u) [CommRing R] [Algebra k R]

/-- Local conditions refer only to splitting tests, expression evaluation and
the two membership answers at each common input. -/
def conditions : ObjectProperty (Object R σ) := fun A =>
  (m = .split → localSplit R σ A) ∧ Equations.conditions P.equation R A ∧
    ∀ i, Tests A (P.inclusion i)

/-- The native full subcategory tests the submodule order itself. -/
def valid : ObjectProperty (Diagrams R σ) := fun A =>
  (m = .split → Split A) ∧
    (∀ l, ((P.equation l).mapScalars (algebraMap k R)).holds A.toTensorStructure) ∧
      ∀ i, Holds A (P.inclusion i)

/-- The original diagrams and all their structure-preserving maps. -/
abbrev Models := (valid P m R).FullSubcategory

/-- The full category of tables satisfying the joint test. -/
abbrev Tables := (conditions P m R).FullSubcategory

/-- Each clause is checked on the same tensor in the two declared positions. -/
theorem conditions_iff (A : Object R σ) : conditions P m R A ↔ valid P m R A.assemble :=
  and_congr (imp_congr_right fun _ => localSplit_iff A)
    (and_congr (Equations.conditions_iff P.equation R A)
      (forall_congr' fun i => tests_iff A (P.inclusion i)))

/-- Assembly passes the tests without changing any of the graph maps. -/
def assembly : Tables P m R ⥤ Models P m R :=
  ReadingFunctor.restrict (A := Object.assembly R σ) (P := conditions P m R) (Q := valid P m R)
    (conditions_iff P m R)

/-- At fixed endpoints the inverse on maps recovers the whole graph comparison. -/
def homEquiv (A B : Tables P m R) :
    (A ⟶ B) ≃ ((assembly P m R).obj A ⟶ (assembly P m R).obj B) where
  toFun := (assembly P m R).map
  invFun g := ObjectProperty.homMk ((Object.homEquiv A.obj B.obj).symm g.hom)
  left_inv f := ObjectProperty.hom_ext _ ((Object.homEquiv A.obj B.obj).symm_apply_apply f.hom)
  right_inv g := ObjectProperty.hom_ext _ ((Object.homEquiv A.obj B.obj).apply_symm_apply g.hom)

/-- The forward map is induced by the actual assembly functor. -/
theorem homEquiv_apply {A B : Tables P m R} (f : A ⟶ B) :
    homEquiv P m R A B f = (assembly P m R).map f := rfl

/-- The full reading and assembly comparison with no chosen Law witnesses. -/
def modelIso : Cat.of (Models P m R) ≅ Cat.of (Tables P m R) :=
  ReadingFunctor.restrictIso (A := Object.assembly R σ) (P := conditions P m R) (Q := valid P m R)
    (conditions_iff P m R) Object.read Object.assemble_read (Object.fullyFaithful R σ)
    Object.read_assemble

/-- Read the entire diagram into the local full subcategory. -/
def reading : Models P m R ⥤ Tables P m R := (modelIso P m R).hom.toFunctor

/-- The resulting entries are precisely those of the given model. -/
theorem reading_obj (X : Models P m R) : ((reading P m R).obj X).obj = Object.read X.obj :=
  ReadingFunctor.restrictIso_hom_obj (A := Object.assembly R σ)
    (P := conditions P m R) (Q := valid P m R) (conditions_iff P m R)
    Object.read Object.assemble_read (Object.fullyFaithful R σ) Object.read_assemble X

/-- Reading followed by assembly returns every original diagram and map. -/
theorem reading_assembly : reading P m R ⋙ assembly P m R = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (modelIso P m R).hom_inv_id

/-- The reverse composite recovers all entries and graph maps. -/
theorem assembly_reading : assembly P m R ⋙ reading P m R = 𝟭 _ :=
  ReadingFunctor.restrictIso_assembly_reading (A := Object.assembly R σ)
    (P := conditions P m R) (Q := valid P m R) (conditions_iff P m R)
    Object.read Object.assemble_read (Object.fullyFaithful R σ) Object.read_assemble

end SHIGURE.Reconstruction.TensorDomains.Inclusions
