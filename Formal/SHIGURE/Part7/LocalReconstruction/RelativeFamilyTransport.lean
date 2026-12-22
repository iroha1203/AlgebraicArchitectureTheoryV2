import Formal.SHIGURE.Part7.LocalReconstruction.RelativeInput

/-! # Reading Equation (20.2a) and all moving-rule comparisons

The primitive local graph defines an evaluation on the independently
constructed local records. For naturality first identify the transported
mark, then apply the original evaluation's naturality to the assembled
record and that mark. This step precedes the membership test in V.
The two pullback arrows then give a family comparison. The unit and
compositor equations reduce to those on records because the other two
components are discrete.

## Implementation notes

Read the data of Construction 20.5 before imposing the allowed subset. This preserves
the equality of values on moving marks required by Equation (20.2a). Restricting first
to accepted solutions would supply no comparison on rejected inputs.
-/

noncomputable section

universe b h v u w m k i j l n

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Limits ConstrainedChanges SolutionFamily

namespace Presentation

variable {U : Type b} [Category.{h} U] {R : Records.{b,h,v,u,w,m} U}
  (P : Presentation.{b,h,v,u,w,m,i,j,l,n} R)
  (A : Evaluation.{b,h,v,u,w,m,k} R)

attribute [local instance] native named

/-- Exactly the forward subfunctor law is needed along a coefficient map. -/
theorem promotes {a b : U} (τ : a ⟶ b) :
    (P.tables A a).promotes (P.tables A b) (A.values.map τ) :=
  fun _ h => A.allowed.map τ h

/-- The local analogue of (20.2a) is an equality of the original values.
The mark can affect the result, so the proof uses its transport formula. -/
theorem natural {a b : U} (τ : a ⟶ b) (x : P.Fixed a) :
    ((P.tables A b).evaluation.obj ((P.localRecords.carry τ).obj x)).as =
      A.values.map τ (((P.tables A a).evaluation.obj x).as) := by
  obtain ⟨c,⟨⟨⟩⟩,α⟩ := x
  let x := endpointFiberObj (P.endpoint a) (P.input a) c α
  let y := (P.assembleFixed a).obj x
  have he :
      (P.localRecords.carry τ).obj x = (P.readFixed b).obj ((R.carry τ).obj y) := by
    exact congrArg (fun q => endpointFiberObj (P.endpoint b) (P.input b)
      ((P.localRecords.carry τ).obj x).fst q) (P.carry_mark τ x)
  change ((P.tables A b).evaluation.obj ((P.localRecords.carry τ).obj x)).as = _
  rw [he,P.value_read,P.value]
  exact A.natural τ y.fst y.iso

/-- The same set-valued functor E and its subfunctor V, with evaluation
defined from the primitive graph on the local records. -/
def evaluation : Evaluation.{b,h,j,i,l,n,k} P.localRecords where
  values := A.values
  allowed := A.allowed
  read a c α := ((P.tables A a).evaluation.obj
    (endpointFiberObj (P.endpoint a) (P.input a) c α)).as
  invariant a {c d} γ α α' h := (P.tables A a).invariant
    (endpointFiberHom (P.endpoint a) (P.input a)
      (x := endpointFiberObj _ _ c α) (y := endpointFiberObj _ _ d α') γ h)
  natural τ c α := P.natural A τ (endpointFiberObj _ _ c α)

/-- The two independently evaluated solution fibers of Construction 20.5. -/
def atInput (a : U) : A.family.obj ⟨a⟩ ≌ (P.evaluation A).family.obj ⟨a⟩ :=
  (P.fiberEquivalence A a).symm

/-- Reading the record component with its original coherent unit and compositor. -/
def recordReading : FamilyComparison R.changes P.localRecords.changes :=
  equivalentFiberRestoration R.changes P.records (fun a => (P.record a).symm)

/-- The fixed equation after a moving-rule comparison. The native square
is the one comparing a push with the push of a round trip. -/
theorem carry_square {a b : U} (τ : a ⟶ b) (x : R.Marked a) :
    (P.endpoint b).map ((P.recordReading.naturality τ).hom.app x.fst) ≫
      (P.localRecords.carryIso τ ((P.readFixed a).obj x).fst
        ((P.readFixed a).obj x).iso).hom =
    ((P.readFixed b).obj ((R.carry τ).obj x)).iso.hom := by
  rw [P.carry_mark τ ((P.readFixed a).obj x)]
  exact endpointFiber_hom_condition (P.endpoint b) (P.input b)
    ((P.readFixed b).map ((R.carry τ).map ((P.restore a).inv.app x)))

/-- Every comparison lies over precisely the given endpoint comparison
and the same element of the transported allowed set. -/
def move {a b : U} (τ : a ⟶ b) (x : A.family.obj ⟨a⟩) :
    (P.atInput A b).functor.obj ((A.family.map τ.toLoc).toFunctor.obj x) ⟶
      ((P.evaluation A).family.map τ.toLoc).toFunctor.obj ((P.atInput A a).functor.obj x) :=
  ⟨endpointFiberHom (P.endpoint b) (P.input b)
    ((P.recordReading.naturality τ).hom.app x.fst.fst) (P.carry_square τ x.fst),
      𝟙 _,Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _⟩

/-- The two discrete components leave no extra choice of comparison. -/
private theorem ext {a : U} {x y : (P.evaluation A).family.obj ⟨a⟩}
    {f g : x ⟶ y} (eq : f.fst.fst = g.fst.fst) : f = g :=
  CategoricalPullback.hom_ext
    (CategoricalPullback.hom_ext eq (Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _))
    (Discrete.instSubsingletonDiscreteHom _ _ |>.elim _ _)

/-- Naturality over *all* input comparisons. The terminal and value
components are discrete, including in the presence of nontrivial isotropy. -/
def movement {a b : U} (τ : a ⟶ b) :
    (A.family.map τ.toLoc).toFunctor ⋙ (P.atInput A b).functor ≅
      (P.atInput A a).functor ⋙ ((P.evaluation A).family.map τ.toLoc).toFunctor :=
  NatIso.ofComponents (fun x => asIso (P.move A τ x)) (by
    intro x y f
    apply P.ext A
    exact (P.recordReading.naturality τ).hom.naturality f.fst.fst)

/-- No transport of *solutions* is assumed. Both sides are the actual
solution pseudofunctors of Construction 20.5. -/
def comparison : FamilyComparison A.family (P.evaluation A).family where
  app a := (P.atInput A a).functor
  naturality := P.movement A
  unit a x := by
    apply P.ext A
    exact P.recordReading.unit a x.fst.fst
  composition τ σ x := by
    apply P.ext A
    exact P.recordReading.composition τ σ x.fst.fst

end Presentation

end SHIGURE.Reconstruction.Relative
