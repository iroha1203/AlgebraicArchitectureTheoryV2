import Formal.SHIGURE.Part1.Pullback

/-! # Primitive preservation and all model arrows

Construction 7.5 and Theorem 7.6, for a fixed actual interpretation and
independently chosen Part I models. The raw data is a family of functions
between the corresponding carriers. The predicate `PrimitivePreserves`
spells out the translated primitive equations using the Part I typed term
and positive-formula AST. No model arrow is an input to that predicate.

## Implementation notes

The equations use `Term.Evaluates`: this is the value-graph reading of a
partial term in Construction 7.5, and records both its definedness and its
specified value. The partial-domain clause is also retained explicitly.
It is forward preservation, with no reflection requirement. The existing
`Interpretation.pullback_graph_iff` connects these equations to the actual
pullback structure; it discharges all replacement-definedness obligations
from the interpretation rather than adding assumptions about the models.

This file treats the primitives of `Signature`: ordinary total operations,
positive relations, partial operations and their domains, and quantities.
Additional observation declarations and the mixed signature with shared
fixed sorts belong to the comparison-presentation construction.
-/

universe u

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}}

/-- Construction 7.5: arbitrary functions on the source sorts, with target
carriers retyped by the fixed actual interpretation. -/
def CarrierMaps (u : Interpretation S T) (A : Model S) (B : Model T) :=
  ∀ s, A.obj.carrier s → B.obj.carrier (u.onSort s)

/-- Construction 7.5: the primitive equations on raw carrier maps.
All premises are the independently chosen models and the actual interpretation;
the fields are the displayed preservation conditions, not prebuilt arrows. -/
structure PrimitivePreserves (u : Interpretation S T) (A : Model S) (B : Model T)
    (H : CarrierMaps u A B) : Prop where
  /-- The ordinary operation equation, read as a translated value graph. -/
  total (f : S.signature.Total)
      (xs : Assignment A.obj.carrier (S.signature.totalArity f).inputs) :
    (u.translation.operation (.total f)).Evaluates B.obj
      ((xs.map H).mapSorts u.onSort) (H _ (A.obj.total f xs))
  /-- Positive relation membership is preserved in the direction displayed in 7.5. -/
  relation (r : S.signature.Rel)
      (xs : Assignment A.obj.carrier (S.signature.relInputs r)) :
    xs ∈ A.obj.relation r →
      (u.translation.relation r).Holds B.obj ((xs.map H).mapSorts u.onSort)
  /-- Every source partial-domain input satisfies its translated target domain. -/
  partialDomain (p : S.signature.Partial)
      (xs : Assignment A.obj.carrier (S.signature.partialArity p).inputs) :
    xs ∈ A.obj.partialDomain p →
      (u.translation.partialDomain p).Holds B.obj ((xs.map H).mapSorts u.onSort)
  /-- On the source domain, the translated partial term takes the mapped source value. -/
  partialValue (p : S.signature.Partial) (xs : A.obj.partialDomain p) :
    (u.translation.operation (.partialOp p)).Evaluates B.obj
      ((xs.val.map H).mapSorts u.onSort) (H _ (A.obj.partialValue p xs))
  /-- The quantity equation uses the carrier map at its declared value sort. -/
  quantity (q : S.signature.Quantity)
      (xs : Assignment A.obj.carrier (S.signature.quantityArity q).inputs) :
    (u.translation.operation (.quantity q)).Evaluates B.obj
      ((xs.map H).mapSorts u.onSort) (H _ (A.obj.quantity q xs))

namespace PrimitivePreserves

variable {u : Interpretation S T} {A : Model S} {B : Model T} {H : CarrierMaps u A B}

/-- Theorem 7.6 reconstruction step. The interpretation's pullback graph equivalence converts
primitive value witnesses into commutation equations for a structure map. -/
noncomputable def toStructureMap (preserves : PrimitivePreserves u A B H) :
    StructureMap A.obj (u.pullback.obj B).obj where
  onSort := H
  total_comm f xs := by
    have graph := (u.pullback_graph_iff B.obj B.property (.total f) (xs.map H)
      (H _ (A.obj.total f xs))).2 (preserves.total f xs)
    exact (((u.pullback.obj B).obj.graph_total_iff f _ _).1 graph).symm
  relation_mem r xs held :=
    (u.pullback_relation_iff B.obj B.property r (xs.map H)).2
      (preserves.relation r xs held)
  partial_mem p xs held :=
    (u.pullback_partialDomain_iff B.obj B.property p (xs.map H)).2
      (preserves.partialDomain p xs held)
  partial_comm p xs := by
    have graph := (u.pullback_graph_iff B.obj B.property (.partialOp p) (xs.val.map H)
      (H _ (A.obj.partialValue p xs))).2 (preserves.partialValue p xs)
    exact (((u.pullback.obj B).obj.graph_partial_iff p _ _).1 graph).2.symm
  quantity_comm q xs := by
    have graph := (u.pullback_graph_iff B.obj B.property (.quantity q) (xs.map H)
      (H _ (A.obj.quantity q xs))).2 (preserves.quantity q xs)
    exact (((u.pullback.obj B).obj.graph_quantity_iff q _ _).1 graph).symm

/-- Theorem 7.6, forward construction: raw primitive equations produce an actual
arrow in the full category of models. -/
noncomputable def toModelHom (preserves : PrimitivePreserves u A B H) : A ⟶ u.pullback.obj B :=
  ObjectProperty.homMk preserves.toStructureMap

/-- API normal form: reading a constructed map returns the original raw function. -/
@[simp] theorem toModelHom_apply (preserves : PrimitivePreserves u A B H)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    preserves.toModelHom.hom.onSort s x = H s x := rfl

/-- The primitive equations transport every well-typed, possibly partial source term
through its actual translation. This is the term API for the raw conditions. -/
theorem evaluates_map (preserves : PrimitivePreserves u A B H)
    {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (t : Term S.signature Γ s) (xs : Assignment A.obj.carrier Γ) (y : A.obj.carrier s)
    (evaluates : t.Evaluates A.obj xs y) :
    (u.translation.term t).Evaluates B.obj ((xs.map H).mapSorts u.onSort) (H s y) :=
  (u.pullback_evaluates_iff B.obj B.property t (xs.map H) (H s y)).1
    (preserves.toStructureMap.evaluates_map t xs y evaluates)

/-- The primitive equations transport all positive formulas, without relation reflection. -/
theorem holds_map (preserves : PrimitivePreserves u A B H)
    {Γ : List S.signature.SortType} (p : Formula S.signature Γ)
    (xs : Assignment A.obj.carrier Γ) (held : p.Holds A.obj xs) :
    (u.translation.formula p).Holds B.obj ((xs.map H).mapSorts u.onSort) :=
  (u.pullback_formula_iff B.obj B.property p (xs.map H)).1
    (preserves.toStructureMap.holds_map p xs held)

end PrimitivePreserves

/-- Construction 7.5 at fixed independent endpoints: all raw carrier families
satisfying the translated primitive equations. -/
def PrimitiveModelMap (u : Interpretation S T) (A : Model S) (B : Model T) :=
  {H : CarrierMaps u A B // PrimitivePreserves u A B H}

namespace PrimitiveModelMap

variable {u : Interpretation S T} {A : Model S} {B : Model T}

/-- Read the raw carrier functions of a primitive comparison. -/
def onSort (comparison : PrimitiveModelMap u A B) : CarrierMaps u A B := comparison.val

/-- Read the primitive equations without unfolding the subtype presentation. -/
theorem preserves (comparison : PrimitiveModelMap u A B) :
    PrimitivePreserves u A B comparison.onSort := comparison.property

/-- Primitive comparisons are determined by their carrier values. -/
@[ext] theorem ext {left right : PrimitiveModelMap u A B}
    (same : ∀ s x, left.onSort s x = right.onSort s x) : left = right :=
  Subtype.ext (funext fun s => funext (same s))

/-- Recover the model arrow from the raw functions and their primitive equations. -/
noncomputable def toModelHom (comparison : PrimitiveModelMap u A B) : A ⟶ u.pullback.obj B :=
  comparison.preserves.toModelHom

/-- API normal form: the recovered arrow acts by the supplied raw carrier functions. -/
@[simp] theorem toModelHom_apply (comparison : PrimitiveModelMap u A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    comparison.toModelHom.hom.onSort s x = comparison.onSort s x := rfl

/-- Theorem 7.6, inverse construction: an arbitrary actual model arrow satisfies
all translated primitive equations. The source and target models remain independent. -/
noncomputable def ofModelHom (h : A ⟶ u.pullback.obj B) : PrimitiveModelMap u A B :=
  ⟨h.hom.onSort, {
    total := fun f xs =>
      (u.pullback_graph_iff B.obj B.property (.total f) (xs.map h.hom.onSort)
        (h.hom.onSort _ (A.obj.total f xs))).1
        (((u.pullback.obj B).obj.graph_total_iff f _ _).2 (h.hom.total_comm f xs).symm)
    relation := fun r xs held =>
      (u.pullback_relation_iff B.obj B.property r _).1 (h.hom.relation_mem r xs held)
    partialDomain := fun p xs held =>
      (u.pullback_partialDomain_iff B.obj B.property p _).1 (h.hom.partial_mem p xs held)
    partialValue := fun p xs =>
      (u.pullback_graph_iff B.obj B.property (.partialOp p) (xs.val.map h.hom.onSort)
        (h.hom.onSort _ (A.obj.partialValue p xs))).1
        (((u.pullback.obj B).obj.graph_partial_iff p _ _).2
          ⟨h.hom.partial_mem p xs.val xs.property, (h.hom.partial_comm p xs).symm⟩)
    quantity := fun q xs =>
      (u.pullback_graph_iff B.obj B.property (.quantity q) (xs.map h.hom.onSort)
        (h.hom.onSort _ (A.obj.quantity q xs))).1
        (((u.pullback.obj B).obj.graph_quantity_iff q _ _).2 (h.hom.quantity_comm q xs).symm) }⟩

/-- API normal form: the primitive comparison reads exactly the original arrow's components. -/
@[simp] theorem ofModelHom_apply (h : A ⟶ u.pullback.obj B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (ofModelHom h).onSort s x = h.hom.onSort s x := rfl

/-- Reading and reconstructing a model arrow returns the entire original arrow. -/
@[simp] theorem toModelHom_ofModelHom (h : A ⟶ u.pullback.obj B) :
    (ofModelHom h).toModelHom = h := Model.hom_ext fun _ _ => rfl

/-- Reconstructing and reading a primitive comparison returns its original raw data. -/
@[simp] theorem ofModelHom_toModelHom (comparison : PrimitiveModelMap u A B) :
    ofModelHom comparison.toModelHom = comparison := ext fun _ _ => rfl

/-- Theorem 7.6 at fixed interpretation and independent fixed endpoints:
the raw primitive equations present the entire actual model Hom set. -/
noncomputable def modelHomEquiv (u : Interpretation S T) (A : Model S) (B : Model T) :
    PrimitiveModelMap u A B ≃ (A ⟶ u.pullback.obj B) where
  toFun := toModelHom
  invFun := ofModelHom
  left_inv := ofModelHom_toModelHom
  right_inv := toModelHom_ofModelHom

/-- The equivalence preserves the original raw carrier family, point by point. -/
theorem modelHomEquiv_apply (comparison : PrimitiveModelMap u A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (modelHomEquiv u A B comparison).hom.onSort s x = comparison.onSort s x := rfl

/-- Every actual model arrow occurs in the primitive presentation. -/
theorem toModelHom_surjective :
    Function.Surjective (toModelHom (u := u) (A := A) (B := B)) :=
  (modelHomEquiv u A B).surjective

/-- A raw family satisfies the equations exactly when it is the carrier family
of an actual model arrow. No restriction to a selected class of arrows occurs. -/
theorem preserves_iff_exists_modelHom (H : CarrierMaps u A B) :
    PrimitivePreserves u A B H ↔
      ∃ h : A ⟶ u.pullback.obj B, ∀ s x, h.hom.onSort s x = H s x := by
  constructor
  · intro preserves
    exact ⟨preserves.toModelHom, fun _ _ => rfl⟩
  · rintro ⟨h, same⟩
    have carrier_eq : h.hom.onSort = H := funext fun s => funext (same s)
    exact carrier_eq ▸ (ofModelHom h).preserves

end PrimitiveModelMap

end SHIGURE.SemanticChanges
