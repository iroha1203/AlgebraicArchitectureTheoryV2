import Formal.SHIGURE.Part3.SemanticChanges.CopyingSharedPrimitivePreservation
import Formal.SHIGURE.Part3.SemanticChanges.CopyingChosenContextAdapter

/-! # Native transport of fixed copying reducts

The actual theory and coefficient functors act on the existing fixed copying
models. A strict equality between native model objects induces an isomorphism
whose carrier arrows are the identity on the prescribed shared structure.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CopyingTheory

open AlgebraicGeometry CategoryTheory SHIGURE.Copying

variable {S T : Theory.{u}} {K : Signature.{u}} {X Y : Scheme.{u}}

namespace FixedCopyingModel

variable {names : Subsignature K S.signature}
  {data : SheafStructure K (Scheme.zariskiTopology.over X)}

/-- Equality of whole native models transports every carrier by equality. -/
theorem modelEq_onSort {A B : Models S X} (e : A = B) (s : S.signature.SortType) :
    (eqToHom e).hom.onSort s =
      eqToHom (congrArg (fun M : Models S X => M.obj.carrier s) e) := by
  cases e
  rfl

/-- Equality cells of native functors act by shared identity on the fixed endpoints. -/
theorem fixes_modelEq (A B : FixedCopyingModel names data) (e : A.model = B.model) :
    FixesCarriers A B (eqToHom e) := by
  intro s
  exact modelEq_onSort e (names.val.onSort s)

/-- Two fixed endpoints with equal whole native models are literally equal. -/
theorem eq_of_model_eq {A B : FixedCopyingModel names data} (e : A.model = B.model) :
    A = B := by
  cases A
  cases B
  cases e
  rfl

/-- The original native equality cell lifts to the fixed category on both endpoints. -/
def isoOfModelEq (A B : FixedCopyingModel names data) (e : A.model = B.model) : A ≅ B :=
  eqToIso (eq_of_model_eq e)

/-- For equal underlying models with the shared data of Construction 7.5, `simp` reduces the
underlying forward map of `isoOfModelEq` to `eqToHom e`. -/
@[simp] theorem isoOfModelEq_hom (A B : FixedCopyingModel names data) (e : A.model = B.model) :
    Hom.modelHom (isoOfModelEq A B e).hom = eqToHom e :=
  eqToHom_map (forget (names := names) (data := data)) (eq_of_model_eq e)

/-- Coefficient restriction acts on the prescribed entire shared sheaf structure. -/
def coefficientEndpoint (f : Y ⟶ X) (A : FixedCopyingModel names data) :
    FixedCopyingModel names (restrictStructure f data) where
  model := (restrictCopyingCoefficients S f).obj A.model
  fixed := (restrictStructure_restrictDeclarations f names.val A.model.obj).symm.trans
    (congrArg (restrictStructure f) A.fixed)

/-- The native coefficient action applies the same sheaf pullback to every fixed carrier. -/
theorem coefficient_fixes (f : Y ⟶ X) {A B : FixedCopyingModel names data}
    {h : A.model ⟶ B.model} (hh : FixesCarriers A B h) :
    FixesCarriers (coefficientEndpoint f A) (coefficientEndpoint f B)
      ((restrictCopyingCoefficients S f).map h) := by
  intro s
  let P := Scheme.zariskiTopology.overMapPullback (Type u) f
  change P.map (h.hom.onSort (names.val.onSort s)) = _
  rw [hh s]
  exact eqToHom_map P _

/-- The original coefficient functor lifts to the category fixing the original shared data. -/
def coefficient (f : Y ⟶ X) :
    FixedCopyingModel names data ⥤ FixedCopyingModel names (restrictStructure f data) where
  obj := coefficientEndpoint f
  map h := Hom.mk ((restrictCopyingCoefficients S f).map (Hom.modelHom h))
    (coefficient_fixes f (Hom.fixes h))
  map_id A := Hom.ext ((restrictCopyingCoefficients S f).map_id A.model)
  map_comp h k := Hom.ext
    ((restrictCopyingCoefficients S f).map_comp (Hom.modelHom h) (Hom.modelHom k))

/-- In the copying case of Setup 7.1, coefficient restriction uses the same sheaf pullback on the
prescribed data and the model, so it commutes with forgetting the fixed reduct. -/
theorem coefficient_forget (f : Y ⟶ X) :
    coefficient (names := names) (data := data) f ⋙ forget =
      forget ⋙ restrictCopyingCoefficients S f := rfl

end FixedCopyingModel

namespace LiteralSharedSyntax

variable {i : Interpretation S T} {left : Subsignature K S.signature}
  {right : Subsignature K T.signature}
  {data : SheafStructure K (Scheme.zariskiTopology.over X)}

/-- Renaming a sort transports the corresponding equality-induced carrier identity. -/
private theorem component_eqToHom_of_eq {C : Type*} [Category* C] {I : Type*}
    {A B : I → C} (m : ∀ s, A s ⟶ B s) {s t : I} (he : s = t)
    {et : A t = B t} (ht : m t = eqToHom et) (es : A s = B s) :
    m s = eqToHom es := by
  cases he
  exact ht

/-- Literal shared naming preserves every shared carrier map in theory pullback. -/
theorem pullback_fixes (h : LiteralSharedSyntax i left right)
    {A B : FixedCopyingModel right data} {f : A.model ⟶ B.model}
    (hf : FixedCopyingModel.FixesCarriers A B f) :
    FixedCopyingModel.FixesCarriers (h.fixedEndpoint A) (h.fixedEndpoint B)
      ((pullback i X).map f) := by
  intro s
  change f.hom.onSort (i.onSort (left.val.onSort s)) = _
  exact component_eqToHom_of_eq f.hom.onSort (congrFun h.sorts s) (hf s) _

/-- The original theory pullback lifts to models with the identical shared reduct. -/
def fixedPullback (h : LiteralSharedSyntax i left right) :
    FixedCopyingModel right data ⥤ FixedCopyingModel left data where
  obj := h.fixedEndpoint
  map f := FixedCopyingModel.Hom.mk ((pullback i X).map (FixedCopyingModel.Hom.modelHom f))
    (h.pullback_fixes (FixedCopyingModel.Hom.fixes f))
  map_id A := FixedCopyingModel.Hom.ext ((pullback i X).map_id A.model)
  map_comp f g := FixedCopyingModel.Hom.ext ((pullback i X).map_comp
    (FixedCopyingModel.Hom.modelHom f) (FixedCopyingModel.Hom.modelHom g))

/-- When the interpretation preserves the shared names literally, forgetting the fixed reduct
recovers the theory pullback of Setup 7.1 on both objects and maps. -/
theorem fixedPullback_forget (h : LiteralSharedSyntax i left right) :
    h.fixedPullback ⋙ FixedCopyingModel.forget (names := left) (data := data) =
      FixedCopyingModel.forget ⋙ pullback i X := rfl

/-- A fixed native state isomorphism retains its original inverse as well. -/
def fixedStateIso (h : LiteralSharedSyntax i left right) {A : FixedCopyingModel left data}
    {B : FixedCopyingModel right data} (e : A.model ≅ (pullback i X).obj B.model)
    (he : FixedCopyingModel.FixesCarriers A (h.fixedEndpoint B) e.hom) :
    A ≅ h.fixedEndpoint B where
  hom := FixedCopyingModel.Hom.mk e.hom he
  inv := FixedCopyingModel.Hom.mk e.inv (by
    intro s
    have component := congrArg
      (fun f : A.model ⟶ A.model => f.hom.onSort (left.val.onSort s)) e.hom_inv_id
    change e.hom.hom.onSort (left.val.onSort s) ≫ e.inv.hom.onSort (left.val.onSort s) = 𝟙 _ at component
    let p := (A.carrier_eq s).trans ((h.fixedEndpoint B).carrier_eq s).symm
    have hhom : e.hom.hom.onSort (left.val.onSort s) = eqToHom p := he s
    rw [hhom] at component
    change e.inv.hom.onSort (left.val.onSort s) = eqToHom p.symm
    calc
      _ = 𝟙 _ ≫ e.inv.hom.onSort (left.val.onSort s) := (Category.id_comp _).symm
      _ = (eqToHom p.symm ≫ eqToHom p) ≫ e.inv.hom.onSort (left.val.onSort s) := by
        rw [eqToHom_trans]
        rfl
      _ = _ := by rw [Category.assoc, component, Category.comp_id])
  hom_inv_id := FixedCopyingModel.Hom.ext e.hom_inv_id
  inv_hom_id := FixedCopyingModel.Hom.ext e.inv_hom_id

end LiteralSharedSyntax

section DeclarationRestriction

open DeclarationContext

variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- The actual declaration reduct retains the entire prescribed shared structure
when the primitive names factor through the closed smaller context. -/
def fixedDeclarationEndpoint (inside : U ≤ V)
    {left : Subsignature K (Selected.theory U).signature}
    {right : Subsignature K (Selected.theory V).signature}
    {data : SheafStructure K (Scheme.zariskiTopology.over X)}
    (kept : LiteralSharedSyntax (SetTheory.contextInterpretation inside) left right)
    (A : FixedCopyingModel right data) : FixedCopyingModel left data where
  model := (restrictCopyingPresentation inside X).obj A.model
  fixed := (congrArg (restrictDeclarations left.val)
    (SetTheory.contextInterpretation_copying_obj inside X A.model)).symm.trans
      (kept.fixed_pullback A)

end DeclarationRestriction
end SHIGURE.SemanticChanges.CopyingTheory
