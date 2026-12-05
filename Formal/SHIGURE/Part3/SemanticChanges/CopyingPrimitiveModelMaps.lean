import Formal.SHIGURE.Part3.SemanticChanges.CopyingTheorySemantics

/-! # Translated primitive equations on independent copying sheaf maps

Construction 7.5 and Theorem 7.6 use independent locally split endpoint models
and arbitrary maps of their carrier sheaves. The conditions below read the
translated graphs and predicates before constructing any structure arrow.

## Implementation notes

The existing copying interpretation evaluates translated terms by their unique
graph values. For a partial value the separate domain preservation condition
already supplies its target domain, so uniqueness is used at that actual input.
No common splitting cover or invertibility condition is imposed on the maps.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory
open AlgebraicGeometry CategoryTheory Opposite
variable {S T : Theory.{u}} {X : Scheme.{u}}

/-- Construction 7.5's independent carrier arrows in the existing sheaf category. -/
abbrev CarrierMaps (i : Interpretation S T) (A : Models S X) (B : Models T X) :=
  ∀ s, A.obj.carrier s ⟶ B.obj.carrier (i.onSort s)

/-- Translated primitive equations on raw copying carrier arrows; the endpoints
retain their own model Laws and local splitting data. -/
structure TranslatedPreserves (i : Interpretation S T) (A : Models S X) (B : Models T X)
    (H : CarrierMaps i A B) : Prop where
  /-- The source total value lies on the translated target graph. -/
  total (f : S.signature.Total) (U : (Over X)ᵒᵖ)
      (xs : (sheafTuple A.obj.carrier (S.signature.totalArity f).inputs).val.obj U) :
    Graph i B (.total f) U ((sheafTupleMap H _).val.app U xs)
      ((H _).val.app U ((A.obj.total f).val.app U xs))
  /-- Source relations satisfy the actual translated positive formula. -/
  relation (r : S.signature.Rel) :
    (A.obj.relation r).carrier ≤
      ((predicate i B (i.translation.relation r)).preimage (sheafTupleMap H _)).carrier
  /-- Source domains satisfy the translated target-domain formula. -/
  partialDomain (p : S.signature.Partial) :
    (A.obj.partialDomain p).carrier ≤
      ((predicate i B (i.translation.partialDomain p)).preimage (sheafTupleMap H _)).carrier
  /-- The original partial value lies on the translated graph on its domain. -/
  partialValue (p : S.signature.Partial) (U : (Over X)ᵒᵖ)
      (xs : (A.obj.partialDomain p).toSheaf.val.obj U) :
    Graph i B (.partialOp p) U ((sheafTupleMap H _).val.app U xs.val)
      ((H _).val.app U ((A.obj.partialValue p).val.app U xs))
  /-- Quantities retain their declared value sort under the original carrier map. -/
  quantity (q : S.signature.Quantity) (U : (Over X)ᵒᵖ)
      (xs : (sheafTuple A.obj.carrier (S.signature.quantityArity q).inputs).val.obj U) :
    Graph i B (.quantity q) U ((sheafTupleMap H _).val.app U xs)
      ((H _).val.app U ((A.obj.quantity q).val.app U xs))

namespace TranslatedPreserves
variable {i : Interpretation S T} {A : Models S X} {B : Models T X}
  {H : CarrierMaps i A B}

/-- Theorem 7.6's forward map: translated equations construct the actual native
sheaf structure arrow, using each target graph's unique value. -/
def toStructureHom (h : TranslatedPreserves i A B H) :
    SheafStructure.Hom A.obj ((pullback i X).obj B).obj where
  onSort := H
  preservesTotal f := by
    ext U xs
    exact (total_graph i B f U ((sheafTupleMap H _).val.app U xs)).unique
      (h.total f U xs) (total_graph i B f U _).exists.choose_spec
  preservesRelation := h.relation
  preservesDomain := h.partialDomain
  preservesPartial p := by
    ext U xs
    exact ((partial_graph i B p U ((sheafTupleMap H _).val.app U xs.val)).mp
      (h.partialDomain p U xs.property)).unique (h.partialValue p U xs)
        ((partial_graph i B p U _).mp (h.partialDomain p U xs.property)).exists.choose_spec
  preservesQuantity q := by
    ext U xs
    exact (quantity_graph i B q U ((sheafTupleMap H _).val.app U xs)).unique
      (h.quantity q U xs) (quantity_graph i B q U _).exists.choose_spec

/-- Recover an arrow between the independently chosen locally split models. -/
def toModelHom (h : TranslatedPreserves i A B H) : A ⟶ (pullback i X).obj B :=
  ObjectProperty.homMk h.toStructureHom

/-- The construction retains the original carrier morphism at every sort. -/
@[simp] theorem toModelHom_onSort (h : TranslatedPreserves i A B H) (s) :
    h.toModelHom.hom.onSort s = H s := rfl

end TranslatedPreserves

/-- Construction 7.5 at independent copying endpoints, with raw sheaf maps. -/
def PrimitiveModelMap (i : Interpretation S T) (A : Models S X) (B : Models T X) :=
  {H : CarrierMaps i A B // TranslatedPreserves i A B H}

namespace PrimitiveModelMap
variable {i : Interpretation S T} {A : Models S X} {B : Models T X}

/-- Recover a native model arrow from the independently stated translated equations. -/
def toModelHom (H : PrimitiveModelMap i A B) : A ⟶ (pullback i X).obj B :=
  H.property.toModelHom

/-- Every native model arrow satisfies all the original translated equations. -/
def ofModelHom (f : A ⟶ (pullback i X).obj B) : PrimitiveModelMap i A B :=
  ⟨f.hom.onSort, {
    total := by
      intro a U xs
      have eq := congrArg (fun z => z.val.app U xs) (f.hom.preservesTotal a)
      change (f.hom.onSort _).val.app U ((A.obj.total a).val.app U xs) =
        (total_graph i B a U ((sheafTupleMap f.hom.onSort _).val.app U xs)).exists.choose at eq
      exact eq.symm ▸ (total_graph i B a U _).exists.choose_spec
    relation := f.hom.preservesRelation
    partialDomain := f.hom.preservesDomain
    partialValue := by
      intro p U xs
      have eq := congrArg (fun z => z.val.app U xs) (f.hom.preservesPartial p)
      change (f.hom.onSort _).val.app U ((A.obj.partialValue p).val.app U xs) =
        ((partial_graph i B p U ((sheafTupleMap f.hom.onSort _).val.app U xs.val)).mp
          (f.hom.preservesDomain p U xs.property)).exists.choose at eq
      exact eq.symm ▸ ((partial_graph i B p U _).mp
        (f.hom.preservesDomain p U xs.property)).exists.choose_spec
    quantity := by
      intro a U xs
      have eq := congrArg (fun z => z.val.app U xs) (f.hom.preservesQuantity a)
      change (f.hom.onSort _).val.app U ((A.obj.quantity a).val.app U xs) =
        (quantity_graph i B a U ((sheafTupleMap f.hom.onSort _).val.app U xs)).exists.choose at eq
      exact eq.symm ▸ (quantity_graph i B a U _).exists.choose_spec }⟩

/-- Reading a constructed arrow restores all the original raw carrier maps. -/
@[simp] theorem ofModelHom_toModelHom (H : PrimitiveModelMap i A B) :
    ofModelHom H.toModelHom = H := Subtype.ext rfl

/-- Reconstructing a native arrow returns the entire original arrow. -/
@[simp] theorem toModelHom_ofModelHom (f : A ⟶ (pullback i X).obj B) :
    (ofModelHom f).toModelHom = f :=
  ObjectProperty.hom_ext _ (SheafStructure.Hom.ext rfl)

/-- Theorem 7.6: translated primitive equations present every native copying Hom. -/
def modelHomEquiv (i : Interpretation S T) (A : Models S X) (B : Models T X) :
    PrimitiveModelMap i A B ≃ (A ⟶ (pullback i X).obj B) where
  toFun := toModelHom
  invFun := ofModelHom
  left_inv := ofModelHom_toModelHom
  right_inv := toModelHom_ofModelHom

/-- The all-Hom equivalence retains the whole carrier sheaf morphism at each sort. -/
@[simp] theorem modelHomEquiv_onSort (H : PrimitiveModelMap i A B) (s) :
    (modelHomEquiv i A B H).hom.onSort s = H.val s := rfl

end PrimitiveModelMap
end SHIGURE.SemanticChanges.CopyingTheory
