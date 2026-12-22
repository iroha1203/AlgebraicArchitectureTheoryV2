import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleFamilies
import Formal.SHIGURE.Part7.LocalReconstruction.TensorGraphModels

/-! # Native and tensor inputs for Theorem 22.5

Supply the primitive rows from the model theorems themselves. Their
cores, marked changes, diagram completions and indexed solution families
are obtained by the constructors of `Row`. The marked-change tests below
identify the images on unrestricted state maps.

## Implementation notes

Use the original model isomorphisms for the ordinary and tensor theories of §22.2. The
comparison on arrow groupoids is then induced by the known Hom correspondence.
Postulating an equivalence for each marked-change problem would leave the fixed
identification unaccounted for.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory ConstrainedChanges SemanticChanges

namespace Modes

/-- At one fixed native theory use the table comparison of Theorem 22.2. -/
def native (T : Theory.{u}) : Row (Model T) := Row.ofIso (LocalModel.modelIso T)

/-- The native mode with varying theories retains every interpretation. -/
def total : Row TotalModel.{u} := Row.ofIso Translated.totalIso

/-- With a fixed endpoint, Theorem 22.5 reads the underlying change and its base
interpretation in the ordinary total-model category. -/
theorem native_fixed (p : EndpointChoice) (a : ModelGroupoid TotalModel.{u})
    (x : EndpointFiber (p.functor _) a) :
    let f := ((total.fixed p a).functor.obj x).fst.of.hom
    f = Translated.homEquiv _ _ x.fst.of.hom ∧ f.base = x.fst.of.hom.base :=
  ⟨rfl,rfl⟩

variable {k : Type u} [CommRing k] (P : SemanticChanges.TensorTheory.Presentation k)
    (R : Type u) [CommRing R] [Algebra k R]

/-- Tensor structures restricted by all the named Laws at this coefficient. -/
def tensor : Row (SemanticChanges.TensorTheory.Models P R) := Row.ofIso (TensorGraphs.modelIso P R)

/-- The image is the actual unrestricted tensor map on the Law subcategory. -/
theorem tensor_fixed (p : EndpointChoice) (a : ModelGroupoid (SemanticChanges.TensorTheory.Models P R))
    (x : EndpointFiber (p.functor _) a) :
    (((tensor P R).fixed p a).functor.obj x).fst.of.hom =
      (TensorGraphs.reading P R).map x.fst.of.hom := rfl

/-- The two graphs of a fixed tensor identification assemble on every sort. -/
theorem tensor_mark {a b : TensorGraphs.Models P R} (α : a ≅ b)
    (s : P.signature.SortType) (x : (a.obj.carrier s).carrier) (y : (b.obj.carrier s).carrier) :
    ((tensor P R).reading.inverse.map α.hom).hom.onSort s x =
      FunctionGraph.value (α.hom.hom.onSort s).val x ∧
    ((tensor P R).reading.inverse.map α.inv).hom.onSort s y =
      FunctionGraph.value (α.inv.hom.onSort s).val y :=
  ⟨TensorGraphs.assembly_apply P R α.hom s x,TensorGraphs.assembly_apply P R α.inv s y⟩

end Modes

end SHIGURE.Reconstruction.Relative
