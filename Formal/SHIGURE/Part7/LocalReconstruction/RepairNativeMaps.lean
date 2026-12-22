import Formal.SHIGURE.Part7.LocalReconstruction.RepairTheory
import Formal.SHIGURE.Part7.LocalReconstruction.NativeReconstruction

/-! # Recovering active homomorphisms by Theorem 22.2

## Implementation notes

Compare only the models on the actual carriers from Proposition 11.5a.
Their universe lifts do not require any smallness assumption on other
models of the native theory. The two sorts of unary equations recover
equivariance at every element and naturality at every edge. None of the
steps presuppose regular actions or invertible maps.
-/

noncomputable section

universe u v w t i j m n s r

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}

variable (H : Frame K R) {M N : ActionRule.Models H}

/-- The direct action on one sort of the native model. -/
def map (f : M ⟶ N) : model H M ⟶ model H N :=
  ⟨{ onSort := fun x b => ⟨f.app x.down b.down⟩
     total_comm := by
       intro op a
       cases op with
       | shift x g => exact ULift.ext _ _ (f.equivariant x g a.head.down)
       | step e => exact ULift.ext _ _ (f.square e a.head.down)
     relation_mem := fun r => nomatch r
     partial_mem := fun p => nomatch p
     partial_comm := fun p => nomatch p
     quantity_comm := fun q => nomatch q }⟩

/-- The equations at singleton tuples suffice to recover all the active map data. -/
def restore (f : model H M ⟶ model H N) : M ⟶ N where
  app x b := (f.hom.onSort (sort H x) ⟨b⟩).down
  equivariant x g b :=
    congrArg ULift.down (f.hom.total_comm (.shift x g) (assign H M.toActionData b))
  square e b :=
    congrArg ULift.down (f.hom.total_comm (.step e) (assign H M.toActionData b))

/-- All native arrows are exactly the equivariant edge maps of Proposition 11.5a.
Both inverse calculations are pointwise identities for arbitrary maps, since
placing and removing a universe lift cancels by reduction. -/
def maps (M N : ActionRule.Models H) : (M ⟶ N) ≃ (model H M ⟶ model H N) where
  toFun := map H
  invFun := restore H
  left_inv _ := Active.hom_ext fun _ _ => rfl
  right_inv _ := Model.hom_ext fun _ _ => rfl

/-- The comparison from actual actions to the models of the native theory. -/
def realize : ActionRule.Models H ⥤ Model (theory H) where
  obj := model H
  map := map H
  map_id _ := Model.hom_ext fun _ _ => rfl
  map_comp _ _ := Model.hom_ext fun _ _ => rfl

/-- The primitive active theory sits fully faithfully in the native model category. -/
def fullyFaithful : (realize H).FullyFaithful where
  preimage := restore H
  map_preimage {M N} f := (maps H M N).apply_symm_apply f
  preimage_map {M N} f := (maps H M N).symm_apply_apply f

/-- Read the active model by the actual native reading of Theorem 22.2. -/
def reading : ActionRule.Models H ⥤ LocalModel (theory H) :=
  realize H ⋙ LocalModel.reading (theory H)

/-- Assembly after reading is the given realization, on both objects and maps. -/
theorem reading_assembly : reading H ⋙ LocalModel.assembly (theory H) = realize H := by
  change realize H ⋙ (LocalModel.reading (theory H) ⋙ LocalModel.assembly (theory H)) = _
  rw [LocalModel.reading_assembly, Functor.comp_id]

/-- The Hom bijection of (22.2) on the active models from Proposition 11.5a. -/
def homEquiv (M N : ActionRule.Models H) :
    (M ⟶ N) ≃ ((reading H).obj M ⟶ (reading H).obj N) :=
  (maps H M N).trans (LocalModel.homEquiv _ _)

/-- Every value of the active comparison can be queried in its native table. -/
theorem map_entry (f : M ⟶ N) (x : V) (b : M.carrier x) (a : N.carrier x) :
    (homEquiv H M N f).table.graph (sort H x) ⟨b⟩ ⟨a⟩ ↔ f.app x b = a := by
  rw [MapTable.graph_iff]
  change (LocalModel.readHom (map H f)).table.apply (sort H x) ⟨b⟩ = ⟨a⟩ ↔ _
  rw [LocalModel.readHom_apply]
  exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext _ _ h⟩

/-- All local active comparisons extend uniquely to the original active models. -/
theorem unique_map (g : (reading H).obj M ⟶ (reading H).obj N) :
    ∃! f : M ⟶ N, (reading H).map f = g :=
  ⟨(homEquiv H M N).symm g, (homEquiv H M N).apply_symm_apply g,
    fun _ h => (homEquiv H M N).injective (h.trans ((homEquiv H M N).apply_symm_apply g).symm)⟩

end SHIGURE.Reconstruction.RepairRule.Native
