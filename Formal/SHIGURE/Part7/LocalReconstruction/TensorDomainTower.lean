import Formal.SHIGURE.Part7.LocalReconstruction.TensorDomainUnit

/-! # Two changes of coefficients on tensor submodule diagrams

## Implementation notes

The comparison of Theorem 22.2a(1) identifies the domains before
evaluating the partial operations. A statement only about values on
pure input tuples would miss the points represented by sums. The first
step retains every inclusion. For the comparison's target we only need
the partial domains to survive the direct change.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.TensorDomains.Extension

open CategoryTheory TensorRealization TensorDomainStructure
open scoped TensorProduct

variable {R : Type u} [CommRing R] {σ : Signature.{u}}
  {A B : Diagrams R σ}
  (S T : Type u) [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T]

/-- After an admissible first step, the partial domains survive the next
step exactly when they survive the direct extension. -/
theorem allows_iff (a : Allows S A) :
    Allows T (change S A a) ↔ Allows T A :=
  forall_congr' fun p => (opTable A p).domain.change_admits_iff
    (inputTensorBaseChange R A.carrier S (σ.partialArity p).inputs) (a p)

/-- The same comparison for all declared inclusions in Theorem 22.2a(1). -/
theorem keeps_iff (a : Keeps S A) :
    Keeps T (change S A a.2) ↔ Keeps T A :=
  and_congr (forall_congr' fun r => (relTable A r).change_admits_iff
    (inputTensorBaseChange R A.carrier S (σ.relInputs r)) (a.1 r)) (allows_iff S T a.2)

/-- Uniform preservation of the relation and partial-domain inclusions
survives arbitrary further scalar extension. In particular a mode using
this condition need not supply a retraction of each image. -/
theorem keeps_all (h : ∀ (V : Type u) [CommRing V] [Algebra R V], Keeps V A) :
    ∀ (U : Type u) [CommRing U] [Algebra S U], Keeps U (change S A (h S).2) := by
  intro U _ _
  letI : Algebra R U := ((algebraMap S U).comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_eq' rfl
  exact (keeps_iff S U (h S)).mpr (h U)

/-- Changing the name of a partial table along equality also transports
the proof that this particular scalar extension preserves its domain. -/
private theorem operation_congr {K N : Type u} [AddCommGroup N] [Module S N]
    (M : K → ModuleCat.{u} S) (Γ : List K)
    {F G : PartialTables S (InputTensor S M Γ) N} (e : F = G)
    (a : F.domain.Admits T) (b : G.domain.Admits T) :
    operation M Γ T F a = operation M Γ T G b := by
  subst G
  rfl

/-- The relation comparison acts by the tower isomorphism on every input tensor. -/
theorem tower_relation (a : Keeps S A) (b : Allows T A) (r : σ.Rel)
    (x : InputTensor T (extendCarriers S (extendCarriers R A.carrier S) T) (σ.relInputs r)) :
    (relTable (change T (change S A a.2) ((allows_iff S T a.2).mpr b)) r).member.value x ↔
      (relTable (change T A b) r).member.value
        (inputMap (structureScalarTower (R := S) (S := T) A.toTensorStructure).hom _ x) := by
  let Γ := σ.relInputs r
  have t := (relTable A r).tower_member (inputTensorBaseChange R A.carrier S Γ) (a.1 r)
    (inputTensorBaseChange S (extendCarriers R A.carrier S) T Γ)
    (inputTensorBaseChange R A.carrier T Γ) x
  rw [TensorDomains.tower] at t
  exact t

/-- A single submodule tensor witnesses both membership and the output
through each side of the composition comparison. -/
theorem tower_graph (a : Allows S A) (b : Allows T A) (p : σ.Partial)
    (x : InputTensor T (extendCarriers S (extendCarriers R A.carrier S) T)
      (σ.partialArity p).inputs)
    (y : T ⊗[S] (S ⊗[R] A.carrier (σ.partialArity p).output)) :
    let e := structureScalarTower (R := S) (S := T) A.toTensorStructure
    (opTable (change T (change S A a) ((allows_iff S T a).mpr b)) p).graph.value (x, y) ↔
      (opTable (change T A b) p).graph.value (inputMap e.hom _ x, e.hom.onSort _ y) := by
  intro e
  let Γ := (σ.partialArity p).inputs
  let i := inputTensorBaseChange R A.carrier S Γ
  have h := ((opTable A p).domain.change_admits_iff (T := T) i (a p)).mpr (b p)
  have t := (opTable A p).tower_graph i (LinearEquiv.refl S _) (a p)
    (inputTensorBaseChange S (extendCarriers R A.carrier S) T Γ)
    (LinearEquiv.refl T _) (inputTensorBaseChange R A.carrier T Γ)
    (LinearEquiv.refl T _) (b p) x y
  dsimp only [i] at t
  rw [TensorDomains.tower, output_tower] at t
  rw [opTable_change, opTable_change T A b p,
    operation_congr S T (change S A a).carrier Γ (opTable_change S A a p) _ h]
  exact t

/-- Two successive extensions are isomorphic to direct extension, including
the complete graphs of every partial operation in the diagram. -/
def towerIso (a : Keeps S A) (b : Allows T A) :
    change T (change S A a.2) ((allows_iff S T a.2).mpr b) ≅ change T A b :=
  isoOfTests (structureScalarTower (R := S) (S := T) A.toTensorStructure)
    (tower_relation S T a b) (tower_graph S T a.2 b)

/-- On each sort the comparison uses the scalar multiplication from the
original coefficient tower, with no choices on the submodules. -/
theorem towerIso_onSort (a : Keeps S A) (b : Allows T A) (s : σ.SortType) :
    ((towerIso S T a b).hom.val s).hom =
      (scalarTower (k := R) (R := S) (S := T) (M := A.carrier s)).toLinearMap := rfl

/-- Naturality is valid on every comparison of the given two diagrams. -/
theorem tower_natural (a : Keeps S A) (b : Allows T A)
    (c : Keeps S B) (d : Allows T B) (f : A ⟶ B) :
    changeMap T ((allows_iff S T a.2).mpr b) ((allows_iff S T c.2).mpr d)
        (changeMap S a.2 c.2 f) ≫ (towerIso S T c d).hom =
      (towerIso S T a b).hom ≫ changeMap T b d f :=
  hom_ext fun s => congrFun (congrArg TensorStructure.Hom.onSort
    ((scalarTowerNatIso (k := R) (R := S) (S := T) σ).hom.naturality (forgetHom f))) s

end SHIGURE.Reconstruction.TensorDomains.Extension
