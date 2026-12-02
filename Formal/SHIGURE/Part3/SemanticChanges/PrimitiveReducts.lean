import Formal.SHIGURE.Part3.SemanticChanges.SupportedPrimitiveInputs
import Formal.SHIGURE.Part3.SemanticChanges.ReferencedPrimitiveModels
import Formal.SHIGURE.Part3.SemanticChanges.AmbientPredicateExamples

/-!
# Actual named primitive reducts

A common signature is read at the named primitives of the ambient rule.
Arity casts preserve all input positions and the declared output. The
partial primitive is transported as an inclusion and a value on that
very inclusion. This computation is independent of a candidate reduct.
-/

open CategoryTheory

universe u v w a d t k

namespace SHIGURE.SemanticChanges

variable {K S : Signature.{u}} {C : Cat.{v,w}} {O : Type t} {N : Type k}
variable (r : StructureRule.{u,v,w,t,a,d} S C O) (rk : StructureRule.{u,v,w,k,a,d} K C N)

namespace NamedPrimitiveReduct

private def arrows (A : O) (arity : Arity S.SortType) :=
  (r.input arity.inputs).obj (r.carrier A) ⟶ r.view.obj (r.carrier A arity.output)

private def predicate (A : O) (Γ : List S.SortType) :=
  MonoOver ((r.input Γ).obj (r.carrier A))

private def partialPair (A : O) (arity : Arity S.SortType) :=
  Σ p : MonoOver ((r.input arity.inputs).obj (r.carrier A)), (p.obj.left ⟶ r.view.obj (r.carrier A arity.output))

variable (n : SignatureNames K S) (D : SupportedInputComparison rk r n.onSort)

private def totalAt (A : O) (f : K.Total) :
    arrows r A ⟨(K.totalArity f).inputs.map n.onSort, n.onSort (K.totalArity f).output⟩ :=
  cast (congrArg (arrows r A) (n.totalArity f).symm) (r.total A (n.onTotal f))

private def quantityAt (A : O) (q : K.Quantity) :
    arrows r A ⟨(K.quantityArity q).inputs.map n.onSort, n.onSort (K.quantityArity q).output⟩ :=
  cast (congrArg (arrows r A) (n.quantityArity q).symm) (r.quantity A (n.onQuantity q))

private def relationAt (A : O) (s : K.Rel) :
    predicate r A ((K.relInputs s).map n.onSort) :=
  cast (congrArg (predicate r A) (n.relInputs s).symm) (r.relation A (n.onRel s))

private def partialAt (A : O) (p : K.Partial) :
    partialPair r A ⟨(K.partialArity p).inputs.map n.onSort, n.onSort (K.partialArity p).output⟩ :=
  cast (congrArg (partialPair r A) (n.partialArity p).symm)
    ⟨r.domain A (n.onPartial p), r.partialValue A (n.onPartial p)⟩

private def transferArrow (A : O) (Γ : List K.SortType) (hΓ : DeclProfile K Γ) (s : K.SortType)
    (g : arrows r A ⟨Γ.map n.onSort, n.onSort s⟩) :=
  (D.input A Γ hΓ).hom ≫ (PrimitiveRuleFrame.castFunctor D.sameFrame).map g ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame (r.carrier A (n.onSort s)))

private noncomputable def transferPredicate (A : O) (Γ : List K.SortType) (hΓ : DeclProfile K Γ)
    (p : predicate r A (Γ.map n.onSort)) :=
  reindexPredicate (D.input A Γ hΓ).symm (PrimitiveRuleFrame.castPredicate D.sameFrame p)

/-- Read the entire shared primitive structure from the ambient model and
the actual embedding, before inspecting the proposed reduct functor. -/
noncomputable def diagram (A : O) : PrimitiveDiagram rk (r.carrier A ∘ n.onSort) where
  total f := transferArrow r rk n D A _ (DeclProfile.total f) _ (totalAt r n A f)
  quantity q := transferArrow r rk n D A _ (DeclProfile.quantity q) _ (quantityAt r n A q)
  relation s := transferPredicate r rk n D A _ (DeclProfile.relation s) (relationAt r n A s)
  domain p := transferPredicate r rk n D A _ (DeclProfile.partialOp p) (partialAt r n A p).1
  partialValue p := (PrimitiveRuleFrame.castFunctor D.sameFrame).map (partialAt r n A p).2 ≫
    eqToHom (PrimitiveRuleFrame.cast_view D.sameFrame (r.carrier A (n.onSort (K.partialArity p).output)))

/-- Model-level data of the actual reduct. All five primitive comparisons
refer to the named ambient structure, and maps are read at the retained
sort. The reference object and endpoint maps are supplied separately. -/
structure Realization where
  reduct : r.Category ⥤ rk.Category
  carrier (A : r.Category) (s : K.SortType) :
    rk.carrier (reduct.obj A) s = r.carrier A (n.onSort s)
  primitives (A : r.Category) :
    PrimitiveDiagramAgreement rk
      (PrimitiveDiagram.reindex rk (funext (carrier A)) (primitiveAt rk (reduct.obj A)))
      (diagram r rk n D A)
  map_carrier {A B : r.Category} (f : A ⟶ B) (s : K.SortType) :
    (reduct.map f).val s ≫ eqToHom (carrier B s) =
      eqToHom (carrier A s) ≫ f.val (n.onSort s)

/-- The semantic category over a specified realization of the common
signature, with its chosen identification on every primitive. -/
abbrev Endpoint (R : Realization r rk n D) (M : rk.Category) :=
  ReferencedPrimitiveModel R.reduct M

end NamedPrimitiveReduct

namespace ReferencedPrimitiveExamples

open FixedRelationRepresentativeExample

/-- A singleton carrying the full unary relation. -/
def fullUnary : Structure signature :=
  { AmbientPredicateExamples.emptyRelation with relation := fun _ => Set.univ }

/-- The one directional preservation map exists from the empty to the full relation. -/
def emptyToFull : AmbientPredicateExamples.emptyRelation ⟶ fullUnary where
  onSort _ := id
  total_comm f := nomatch f
  quantity_comm q := nomatch q
  partial_mem p := nomatch p
  partial_comm p := nomatch p
  relation_mem _ _ _ := Set.mem_univ _

/-- The two structures cannot both identify their actual reduct with one reference. -/
theorem no_shared_unary_reference (M : Structure signature)
    (e : AmbientPredicateExamples.emptyRelation ≅ M) (f : fullUnary ≅ M) : False := by
  let g : StructureMap fullUnary AmbientPredicateExamples.emptyRelation := (f ≪≫ e.symm).hom
  let x : Assignment fullUnary.carrier [()] := .cons () .empty
  exact g.relation_mem () x (Set.mem_univ _)

private def flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- The change of reference coordinates can actually exchange two carrier elements. -/
theorem nonidentity_reference :
    (ReferencedPrimitiveModel.identify (ReferencedPrimitiveModel.withCoordinates flip.toIso)
      (ReferencedPrimitiveModel.withCoordinates (Iso.refl Bool))).hom false = true := rfl

end ReferencedPrimitiveExamples

end SHIGURE.SemanticChanges
