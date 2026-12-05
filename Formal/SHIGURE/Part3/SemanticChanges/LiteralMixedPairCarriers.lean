import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonFaithful
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedReadAssembly

/-! # Carrier maps from independently supplied endpoint arrows

Construction 7.5 shares the fixed carriers once. Theorem 7.6 assembles
arbitrary endpoint arrows by their original maps on variable carriers and
the transported identity on the shared carriers.

## Implementation notes

The canonical three-summand carrier is transported to each original mixed
model by its proved whole carrier equality. No carrier elements are chosen.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory SharedPrimitiveNames
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Construction 7.5 carrier API: shared identity and both independent original variable maps. -/
def pairCarrierMap (D : Structure K) {A A' : P.fixedModels D} {B B' : Q.fixedModels D}
    (a : FixedModel.Hom A A') (b : FixedModel.Hom B B') :
    ∀ s, carrier D A B s → carrier D A' B' s
  | .inl _ => id
  | .inr (.inl s) => a.modelHom.hom.onSort s.val
  | .inr (.inr t) => b.modelHom.hom.onSort t.val

/-- Carrier transport helper: conjugation by the same native carrier equality is independent of its sort presentation. -/
private theorem carrierMap_at_equal {I : Type u} {X Y : I → Type u}
    (m : ∀ s, X s → Y s) {s t : I} (same : s = t) {V W : Type u}
    (source : X s = V) (target : Y s = W) (source' : X t = V) (target' : Y t = W) (x : V) :
    cast target (m s (cast source.symm x)) = cast target' (m t (cast source'.symm x)) := by
  cases same
  rfl

/-- Source carrier API: every original endpoint value is retained, including its fixed-reduct casts. -/
theorem pairCarrierMap_left (D : Structure K) {A A' : P.fixedModels D} {B B' : Q.fixedModels D}
    (a : FixedModel.Hom A A') (b : FixedModel.Hom B B')
    (s : P.theory.signature.SortType) (x : A.model.obj.carrier s) :
    cast (left_carrier D A' B' s)
      (pairCarrierMap D a b (leftSort P Q s) (cast (left_carrier D A B s).symm x)) =
        a.modelHom.hom.onSort s x := by
  classical
  by_cases h : s ∈ Set.range P.names.val.onSort
  · obtain ⟨k, rfl⟩ := h
    exact (carrierMap_at_equal (pairCarrierMap D a b)
      (left_fixed _ _ P.names.property.1 k) (left_carrier D A B _) (left_carrier D A' B' _)
      (A.carrier_eq k).symm (A'.carrier_eq k).symm x).trans
      (by simpa only [pairCarrierMap, id_eq, cast_cast] using (a.fixes k x).symm)
  · exact carrierMap_at_equal (pairCarrierMap D a b)
      (left_nonfixed _ _ (⟨s, h⟩ : Nonfixed P.names.val.onSort))
      (left_carrier D A B s) (left_carrier D A' B' s) rfl rfl x

/-- Target carrier API: the independently given target arrow is recovered at every original value. -/
theorem pairCarrierMap_right (D : Structure K) {A A' : P.fixedModels D} {B B' : Q.fixedModels D}
    (a : FixedModel.Hom A A') (b : FixedModel.Hom B B')
    (t : Q.theory.signature.SortType) (x : B.model.obj.carrier t) :
    cast (right_carrier D A' B' t)
      (pairCarrierMap D a b (rightSort P Q t) (cast (right_carrier D A B t).symm x)) =
        b.modelHom.hom.onSort t x := by
  classical
  by_cases h : t ∈ Set.range Q.names.val.onSort
  · obtain ⟨k, rfl⟩ := h
    exact (carrierMap_at_equal (pairCarrierMap D a b)
      (right_fixed _ _ Q.names.property.1 k) (right_carrier D A B _) (right_carrier D A' B' _)
      (B.carrier_eq k).symm (B'.carrier_eq k).symm x).trans
      (by simpa only [pairCarrierMap, id_eq, cast_cast] using (b.fixes k x).symm)
  · exact carrierMap_at_equal (pairCarrierMap D a b)
      (right_nonfixed _ _ (⟨t, h⟩ : Nonfixed Q.names.val.onSort))
      (right_carrier D A B t) (right_carrier D A' B' t) rfl rfl x

/-- Theorem 7.6 carrier construction for all actual mixed objects and all independent endpoint arrows. -/
def mixedPairOnSort (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (a : FixedModel.Hom (readSource f D C) (readSource f D C'))
    (b : FixedModel.Hom (readTarget f D C) (readTarget f D C')) :
    ∀ s, C.model.obj.carrier s → C'.model.obj.carrier s :=
  fun s x => cast (congrFun (readAssembly_carrier f D C') s)
    (pairCarrierMap D a b s (cast (congrFun (readAssembly_carrier f D C).symm s) x))

/-- Mixed carrier API: its entire original source component is the independently given source map. -/
theorem mixedPairOnSort_left (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (a : FixedModel.Hom (readSource f D C) (readSource f D C'))
    (b : FixedModel.Hom (readTarget f D C) (readTarget f D C'))
    (s : P.theory.signature.SortType) (x : (readSource f D C).model.obj.carrier s) :
    mixedPairOnSort f D a b (leftSort P Q s) x = a.modelHom.hom.onSort s x :=
  pairCarrierMap_left D a b s x

/-- Mixed carrier API: the independently supplied target component is also retained on all original values. -/
theorem mixedPairOnSort_right (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (a : FixedModel.Hom (readSource f D C) (readSource f D C'))
    (b : FixedModel.Hom (readTarget f D C) (readTarget f D C'))
    (t : Q.theory.signature.SortType) (x : (readTarget f D C).model.obj.carrier t) :
    mixedPairOnSort f D a b (rightSort P Q t) x = b.modelHom.hom.onSort t x :=
  pairCarrierMap_right D a b t x

/-- Mixed carrier API: shared components are exactly the original transported identities. -/
theorem mixedPairOnSort_shared (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (a : FixedModel.Hom (readSource f D C) (readSource f D C'))
    (b : FixedModel.Hom (readTarget f D C) (readTarget f D C'))
    (k : K.SortType) (x : C.model.obj.carrier (sharedSort P Q k)) :
    mixedPairOnSort f D a b (sharedSort P Q k) x =
      cast ((C.carrier_eq k).trans (C'.carrier_eq k).symm) x := by
  simp only [mixedPairOnSort, sharedSort, pairCarrierMap, id_eq, cast_cast]

end SHIGURE.SemanticChanges.LiteralMixed
