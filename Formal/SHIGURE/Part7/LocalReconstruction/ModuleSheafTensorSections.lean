import Formal.SHIGURE.Part7.LocalReconstruction.MultilinearGraphs
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback
import Formal.SHIGURE.Part2.Schemes.AffineTensorSections

/-! # Tensor operation graphs on all the opens of a scheme

## Implementation notes

The tests are multilinearity on each open and commutation with restriction
of the inputs and output. TensorPosition distinguishes repeated arguments.
For a quasi-coherent family of carriers the canonical pure tensor comparison
on affine opens is an equivalence, also for the empty input list.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TensorRealization
open RealizationFamilies FunctionGraph

variable {X : Scheme.{u}} {S : Type u}

/-- All multilinear operation tables of a fixed arity on a family of
carriers, prior to checking the restrictions. -/
abbrev SectionGraphs (E : S → X.Modules) (a : Arity S) :=
  ∀ U : X.Opens, MultilinearGraphs.Table Γ(X, U)
    (fun i : TensorPosition a.inputs => (E i.1).val.obj (op U))
    ((E a.output).val.obj (op U))

/-- Restricting the output is the same as applying the operation on the
smaller open to all restricted inputs. -/
def Compatible {E : S → X.Modules} {a : Arity S} (d : SectionGraphs E a) : Prop :=
  ∀ ⦃U V : X.Opens⦄ (inside : V ≤ U)
    (x : ∀ i : TensorPosition a.inputs, (E i.1).val.obj (op U)),
    (E a.output).val.map (homOfLE inside).op (value (d U).val x) =
      value (d V).val (fun i => (E i.1).val.map (homOfLE inside).op (x i))

/-- The primitive comparison of all finite queries for one operation. -/
abbrev Operation (E : S → X.Modules) (a : Arity S) := {d : SectionGraphs E a // Compatible d}

/-- Read an actual morphism from the ordered sheaf tensor into its
multilinear graph on every open. -/
def readOperation (E : S → X.Modules) (a : Arity S)
    (g : tensorModules E a.inputs ⟶ E a.output) : Operation E a :=
  ⟨fun U => MultilinearGraphs.read (sectionOperation E U a g), by
    intro U V inside x
    exact (congrArg (fun y => (E a.output).val.map (homOfLE inside).op y)
      (value_ofFun (sectionOperation E U a g) x)).trans
        ((sectionOperation_restrict E inside a g x).trans
          (value_ofFun (sectionOperation E V a g) _).symm)⟩

/-- The raw output of this reading on a tuple is evaluation of the actual
sheaf morphism on its canonical pure tensor section. -/
theorem readOperation_apply (E : S → X.Modules) (a : Arity S)
    (g : tensorModules E a.inputs ⟶ E a.output) (U : X.Opens)
    (x : ∀ i : TensorPosition a.inputs, (E i.1).val.obj (op U)) :
    value ((readOperation E a g).val U).val x =
      g.val.app (op U) (pureTensorSections E U a.inputs x) :=
  value_ofFun (sectionOperation E U a g) x

/-- Ordered finite tensors of the affine section modules identify with
sections of the actual ordered tensor sheaf on the same affine open. -/
def affineInput (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s))
    (U : X.affineOpens) : (ss : List S) →
      InputTensor Γ(X, U.1) (fun s => (E s).val.obj (op U.1)) ss ≃ₗ[Γ(X, U.1)]
        (tensorModules E ss).val.obj (op U.1)
  | [] => inputTensorUnit Γ(X, U.1) (fun s => (E s).val.obj (op U.1))
  | s :: ss =>
    (inputTensorCons Γ(X, U.1) (fun s => (E s).val.obj (op U.1)) s ss).trans
      ((TensorProduct.congr (LinearEquiv.refl Γ(X, U.1) _) (affineInput E hE U ss)).trans
        (affineSectionTensorEquiv (E s) (tensorModules E ss) (hE s)
          (tensorModules_isQuasiCoherent E hE ss) U))

/-- The ordered comparison sends every pure tensor to the section used in
the original scheme operation of Definition 6.1. -/
theorem affineInput_pure (E : S → X.Modules) (hE : ∀ s, IsQuasiCoherentModule (E s))
    (U : X.affineOpens) (ss : List S)
    (x : ∀ i : TensorPosition ss, (E i.1).val.obj (op U.1)) :
    affineInput E hE U ss (PiTensorProduct.tprod Γ(X, U.1) x) =
      pureTensorSections E U.1 ss x := by
  induction ss with
  | nil =>
    exact (inputTensorUnit_tprod Γ(X, U.1) (fun s => (E s).val.obj (op U.1)) x).trans
      (pureTensorSections_nil E U.1 x).symm
  | cons s ss ih =>
    rw [affineInput, LinearEquiv.trans_apply, inputTensorCons_tprod, LinearEquiv.trans_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, ih, pureTensorSections_cons]
    rfl

end SHIGURE.Reconstruction.ModuleSheaf
