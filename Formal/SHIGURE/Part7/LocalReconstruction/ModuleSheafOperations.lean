import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorSections
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorGluing

/-! # From compatible multilinear graphs to a unique tensor-sheaf morphism

## Implementation notes

On each affine open, the tensor of the section modules computes the
sections of the ordered tensor sheaf. Use its universal property first
on those opens. Compatibility on tuples proves naturality on the entire
affine tensor modules. The extension from the affine basis yields the
global morphism, and testing locally recovers the original table even
on non-affine opens.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TensorRealization
open RealizationFamilies FunctionGraph

variable {X : Scheme.{u}} {S : Type u} (E : S → X.Modules)
  (hE : ∀ s, IsQuasiCoherentModule (E s))

include hE in
/-- Ordered pure tensors determine a linear map out of the entire module
of tensor sections over an affine open. -/
theorem affineInput_ext (U : X.affineOpens) (ss : List S) {N : ModuleCat.{u} Γ(X, U.1)}
    {f g : (tensorModules E ss).val.obj (op U.1) ⟶ N}
    (h : ∀ x, f (pureTensorSections E U.1 ss x) = g (pureTensorSections E U.1 ss x)) :
    f = g := by
  have e : f.hom.comp (affineInput E hE U ss).toLinearMap =
      g.hom.comp (affineInput E hE U ss).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change f (affineInput E hE U ss (PiTensorProduct.tprod Γ(X, U.1) x)) =
      g (affineInput E hE U ss (PiTensorProduct.tprod Γ(X, U.1) x))
    rw [affineInput_pure, h]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (affineInput E hE U ss).surjective y
  exact LinearMap.congr_fun e z

include hE in
/-- Pure tuples of sections detect equality of global morphisms out of
the ordered tensor sheaf. Testing on affine opens suffices. -/
theorem tensor_hom_ext (ss : List S) {N : X.Modules} {f g : tensorModules E ss ⟶ N}
    (h : ∀ (U : X.affineOpens) x,
      f.val.app (op U.1) (pureTensorSections E U.1 ss x) =
        g.val.app (op U.1) (pureTensorSections E U.1 ss x)) :
    f = g := by
  apply affine_hom_ext
  intro U x
  exact CategoryTheory.congr_fun (affineInput_ext E hE U ss
    (f := f.val.app (op U.1)) (g := g.val.app (op U.1)) (h U)) x

variable {E} {a : Arity S}

/-- The linear extension on an affine open, obtained from the graph and
the canonical ordered tensor comparison. -/
def affineOperation (d : Operation E a) (U : X.affineOpens) :
    (tensorModules E a.inputs).val.obj (op U.1) ⟶ (E a.output).val.obj (op U.1) :=
  ModuleCat.ofHom (X := (tensorModules E a.inputs).val.obj (op U.1))
    (Y := (E a.output).val.obj (op U.1))
    ((MultilinearGraphs.linear (d.val U.1)).comp (affineInput E hE U a.inputs).symm.toLinearMap)

/-- The original value is recovered on each specified tuple on an affine
open, including the empty tuple. -/
theorem affineOperation_pure (d : Operation E a) (U : X.affineOpens)
    (x : ∀ i : TensorPosition a.inputs, (E i.1).val.obj (op U.1)) :
    affineOperation hE d U (pureTensorSections E U.1 a.inputs x) = value (d.val U.1).val x := by
  rw [← affineInput_pure E hE]
  exact (congrArg (MultilinearGraphs.linear (d.val U.1))
    ((affineInput E hE U a.inputs).symm_apply_apply _)).trans
      (MultilinearGraphs.linear_tprod _ x)

/-- Commutation on input tuples yields the whole linear compatibility
square over every inclusion of affine opens. -/
def operationMaps (d : Operation E a) :
    AffineMaps (tensorModules E a.inputs) (E a.output) where
  app := affineOperation hE d
  natural U V k x := by
    let i := (homOfLE k).op
    let F := ModuleCat.restrictScalars (X.presheaf.map i).hom
    let p := (tensorModules E a.inputs).val.map i ≫ F.map (affineOperation hE d V)
    let q := affineOperation hE d U ≫ (E a.output).val.map i
    have e : p = q := by
      apply affineInput_ext E hE U a.inputs
      intro z
      change affineOperation hE d V ((tensorModules E a.inputs).val.map i
        (pureTensorSections E U.1 a.inputs z)) =
        (E a.output).val.map i (affineOperation hE d U (pureTensorSections E U.1 a.inputs z))
      rw [pureTensorSections_restrict, affineOperation_pure, affineOperation_pure]
      exact (d.property k z).symm
    exact CategoryTheory.congr_fun e x

/-- The global operation on the ordered tensor sheaf, without a global
basis or affine ambient scheme. -/
def assembleOperation (d : Operation E a) : tensorModules E a.inputs ⟶ E a.output :=
  (operationMaps hE d).glue

/-- Recovery on every open. Both sides restrict to the original graph on
each affine subopen. This step does not require a tensor comparison
isomorphism on a non-affine open. -/
theorem assembleOperation_pure (d : Operation E a) (U : X.Opens)
    (x : ∀ i : TensorPosition a.inputs, (E i.1).val.obj (op U)) :
    (assembleOperation hE d).val.app (op U) (pureTensorSections E U a.inputs x) =
      value (d.val U).val x := by
  apply affine_sections_ext (E a.output) (U := U)
  intro V k
  rw [← PresheafOfModules.naturality_apply, pureTensorSections_restrict]
  exact ((operationMaps hE d).glue_apply V _).trans
    ((affineOperation_pure hE d V _).trans (d.property k x).symm)

/-- Multilinear operation graphs on all opens recover precisely the actual
tensor-sheaf morphisms. The inverse sends a morphism to its pure sections. -/
def operationEquiv (a : Arity S) :
    Operation E a ≃ (tensorModules E a.inputs ⟶ E a.output) where
  toFun := assembleOperation hE
  invFun := readOperation E a
  left_inv d := Subtype.ext (funext fun U => Subtype.ext (FunctionGraph.ext fun x =>
    (readOperation_apply E a _ U x).trans (assembleOperation_pure hE d U x)))
  right_inv g := tensor_hom_ext E hE a.inputs fun U x =>
    (assembleOperation_pure hE _ U.1 x).trans (readOperation_apply E a g U.1 x)

include hE in
/-- The necessary and sufficient test refers only to the graphs at
individual opens and commutation of their unique outputs. -/
theorem compatible_iff (d : SectionGraphs E a) :
    Compatible d ↔ ∃! g : tensorModules E a.inputs ⟶ E a.output,
      ∀ U x, g.val.app (op U) (pureTensorSections E U a.inputs x) = value (d U).val x := by
  constructor
  · intro h
    refine ⟨assembleOperation hE ⟨d, h⟩, assembleOperation_pure hE ⟨d, h⟩, ?_⟩
    exact fun g hg => tensor_hom_ext E hE a.inputs fun U x =>
      (hg U.1 x).trans (assembleOperation_pure hE ⟨d, h⟩ U.1 x).symm
  · rintro ⟨g, hg, _⟩
    have e : (readOperation E a g).val = d := funext fun U =>
      Subtype.ext (FunctionGraph.ext fun x =>
        (readOperation_apply E a g U x).trans (hg U x))
    exact e ▸ (readOperation E a g).property

end SHIGURE.Reconstruction.ModuleSheaf
