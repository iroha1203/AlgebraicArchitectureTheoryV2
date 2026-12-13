import Formal.SHIGURE.Part3.SemanticChanges.NativeSpecifiedTensorTwoEdgeData

/-! # The original fixed two-edge tensors with a nonzero unary partial value

The underlying three carriers, fixed constant, whole relation, domains, and
linear state maps are those of the original specified two-edge fixture.
The unary partial now reads its input, so the actual state must preserve the
value as well as the relation and the domain.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory TensorRealization
open scoped TensorProduct

/-- The same native model, with the unary read on its whole typed domain. -/
def readModel (R : CommAlgCat.{0} ℤ) : Specified.Models theory R where
  obj := { (model R).obj with
    partialValue := fun p =>
      (singleArgumentEquiv (model R).obj.carrier (some true)).toLinearMap.comp
        ((model R).obj.dom p).subtype }
  property := (model R).property

/-- Reuse the original linear state maps over a commutative integer algebra to test preservation of
the partial read in Construction 7.5. -/
private def stateLinear (R : CommAlgCat.{0} ℤ) (a : R) :
    (readModel R).obj.toTensorStructure ⟶ (readModel R).obj.toTensorStructure := by
  change (model R).obj.toTensorStructure ⟶ (model R).obj.toTensorStructure
  exact TensorDomainStructure.forgetHom (nativeMap R 0 a).hom

/-- Naturality of unary tensor evaluation supplies preservation of the partial value for the given
state map in Construction 7.5. -/
private theorem read_naturality (R : CommAlgCat.{0} ℤ) (a : R) :
    let F := stateLinear R a
    let e := singleArgumentEquiv (readModel R).obj.carrier (some true)
    (F.onSort (some true)).comp e.toLinearMap =
      e.toLinearMap.comp (TensorDomainStructure.inputMap F [some true]) := by
  intro F e
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change F.onSort (some true) (e (PiTensorProduct.tprod R x)) =
    e (PiTensorProduct.map (fun j : TensorPosition [some true] => F.onSort j.1)
      (PiTensorProduct.tprod R x))
  rw [PiTensorProduct.map_tprod]
  exact (congrArg (F.onSort (some true))
    (singleArgumentEquiv_tprod (readModel R).obj.carrier (some true) x)).trans
      (singleArgumentEquiv_tprod (readModel R).obj.carrier (some true)
        (fun j => F.onSort j.1 (x j))).symm

/-- Both original linear states preserve the nonzero unary partial read. -/
def readState (R : CommAlgCat.{0} ℤ) (a : R) : readModel R ⟶ readModel R :=
  ObjectProperty.homMk (TensorDomainStructure.homOfLinearMaps (stateLinear R a)
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top)
    (fun _ x => DFunLike.congr_fun (read_naturality R a) x.val))

/-- Every component is the original linear family, including both free sorts. -/
theorem readState_original_component (R : CommAlgCat.{0} ℤ) (a : R)
    (s : theory.signature.SortType) :
    (readState R a).hom.val s = (nativeMap R 0 a).hom.val s := rfl

/-- The shared signature lacks relations and partial operations, so equality of tensor structures
fixes the reduct in Construction 7.5. -/
private theorem shared_diagrams_eq {R : CommAlgCat.{0} ℤ}
    {A B : TensorDomainStructure.Diagrams R NativeGateExamples.fixedSignature}
    (tensor : A.toTensorStructure = B.toTensorStructure) : A = B := by
  cases A with
  | mk atensor arel adom aval =>
    cases B with
    | mk btensor brel bdom bval =>
      cases tensor
      have hr : arel = brel := funext fun r => nomatch r
      have hd : adom = bdom := funext fun p => nomatch p
      cases hr
      cases hd
      have hv : aval = bval := funext fun p => nomatch p
      cases hv
      rfl

/-- The fixed datum is the original shared constant and its carrier. -/
def fixedReadModel (R : CommAlgCat.{0} ℤ) :
    FixedModels (P := theory) keptNames R (sharedData R).obj :=
  ⟨readModel R, shared_diagrams_eq rfl⟩

/-- An endomorphism mapping to the identity under the reduct lifts to the fixed fiber in the example
for Construction 7.5. -/
private theorem fixes_of_reduct_id {C D : Type*} [Category C] [Category D] (q : C ⥤ D)
    {d : D} (X : q.Fiber d) (f : X.val ⟶ X.val) (same : q.map f = 𝟙 (q.obj X.val)) :
    NativeFixedReduct.Fixes q X X f := by
  change q.map f ≫ eqToHom X.property = eqToHom X.property
  rw [same, Category.id_comp]

/-- The original θ still fixes the complete original shared datum. -/
def fixedReadState (R : CommAlgCat.{0} ℤ) (a : R) : fixedReadModel R ⟶ fixedReadModel R :=
  (NativeFixedReduct.homEquiv (fixedReduct (P := theory) keptNames R)
    (fixedReadModel R) (fixedReadModel R)).symm ⟨readState R a, by
      apply fixes_of_reduct_id
      apply TensorDomainStructure.hom_ext
      intro s
      cases s
      rfl⟩

/-- The marked pure input belongs to the full actual partial domain. -/
def markedInput (R : CommAlgCat.{0} ℤ) : (readModel R).obj.dom () :=
  ⟨PiTensorProduct.tprod R (fun _ => (1 : R)), Submodule.mem_top⟩

/-- The marked input has the actual value one, which remains nonzero over mod 4 and mod 2. -/
theorem markedInput_read (R : CommAlgCat.{0} ℤ) :
    (readModel R).obj.partialValue () (markedInput R) = (1 : R) :=
  singleArgumentEquiv_tprod (readModel R).obj.carrier (some true) (fun _ => (1 : R))

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
