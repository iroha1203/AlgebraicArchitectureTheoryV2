import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveInterpretationTransport

/-! # Representative, unit and associativity coherence of primitive changes

Theorem 7.7 on actual Part I interpretations: raw horizontal composition
commutes with representative transport and satisfies typed unit and
three-stage associativity laws. All equalities preserve the original carrier
values; the interpretation comparisons are the existing `comp_congr`,
`comp_id`, `id_comp` and `comp_assoc`.

## Implementation notes

The identity raw family is literally the identity function. Its primitive
preservation follows from the actual pullback unit. A small dependent-family
cast lemma proves representative compatibility independently of the internal
representation of model arrows or interpretation derivations.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory
open PrimitiveModelMap

variable {S T U V : Theory.{u}}
  {i i' : Interpretation S T} {j j' : Interpretation T U} {k : Interpretation U V}
  {A : Model S} {B : Model T} {C : Model U} {D : Model V}

/-- API helper: dependent carrier maps commute with simultaneous casts of
the input index and the output sort map. -/
private theorem carrier_comp_cast {X Y : Type u} {M : X → Type u} {N : Y → Type u}
    {f g : X → Y} (maps : f = g) {a b : X} (indices : a = b)
    (K : ∀ t, M t → N (f t)) (x : M a) (output : f a = g b) :
    cast (congrArg N output) (K a x) =
      cast (congrArg N (congrFun maps b)) (K b (cast (congrArg M indices) x)) := by
  cases indices
  cases maps
  rfl

/-- Theorem 7.7: the carrier readout commutes with representative changes
at both stages, retaining the translated middle component. -/
theorem primitiveHorizontal_transport_apply (sameI : i.Equivalent i')
    (sameJ : j.Equivalent j') (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (transportInterpretation (Interpretation.comp_congr sameI sameJ)
      (primitiveHorizontal H K)).onSort s x =
      (transportInterpretation sameJ K).onSort (i'.onSort s)
        ((transportInterpretation sameI H).onSort s x) := by
  simp only [transportInterpretation_apply, primitiveHorizontal_apply]
  exact carrier_comp_cast sameJ.onSort_eq (congrFun sameI.onSort_eq s)
    K.onSort (H.onSort s x) (congrFun (Interpretation.comp_congr sameI sameJ).onSort_eq s)

/-- Theorem 7.7: raw horizontal composition is compatible with changing
both actual interpretation representatives. -/
theorem primitiveHorizontal_transport (sameI : i.Equivalent i')
    (sameJ : j.Equivalent j') (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) :
    transportInterpretation (Interpretation.comp_congr sameI sameJ)
      (primitiveHorizontal H K) =
      primitiveHorizontal (transportInterpretation sameI H) (transportInterpretation sameJ K) := by
  apply PrimitiveModelMap.ext
  intro s x
  exact primitiveHorizontal_transport_apply sameI sameJ H K s x

/-- Theorem 7.7: the actual pullback unit supplies an identity model arrow. -/
def primitiveIdentityModelHom (A : Model S) : A ⟶ (Interpretation.identity S).pullback.obj A :=
  eqToHom (congrArg (fun F : Model S ⥤ Model S => F.obj A)
    (Interpretation.pullback_identity S)).symm

/-- API normal form: the model unit fixes each original carrier input. -/
@[simp] theorem primitiveIdentityModelHom_apply (A : Model S)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (primitiveIdentityModelHom A).hom.onSort s x = x := by
  simp only [primitiveIdentityModelHom, Model.eqToHom_apply]
  rfl

/-- Construction 7.5 and Theorem 7.7: the raw identity changes no carrier value;
its primitive equations follow from the actual pullback unit. -/
def primitiveIdentity (A : Model S) : PrimitiveModelMap (Interpretation.identity S) A A :=
  ⟨fun _ x => x, (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    ⟨primitiveIdentityModelHom A, primitiveIdentityModelHom_apply A⟩⟩

/-- API normal form: the raw identity is the identity at every source sort. -/
@[simp] theorem primitiveIdentity_apply (A : Model S)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (primitiveIdentity A).onSort s x = x := rfl

/-- Recovering the raw identity gives precisely the actual model-unit arrow. -/
theorem primitiveIdentity_toModelHom (A : Model S) :
    (primitiveIdentity A).toModelHom = primitiveIdentityModelHom A := by
  apply Model.hom_ext
  intro s x
  exact (primitiveIdentityModelHom_apply A s x).symm

/-- Theorem 7.7: inserting the source identity recovers the original raw
carrier value after the existing interpretation unit comparison. -/
theorem primitiveHorizontal_comp_id_apply (H : PrimitiveModelMap i A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (transportInterpretation (Interpretation.comp_id i)
      (primitiveHorizontal (primitiveIdentity A) H)).onSort s x = H.onSort s x := by
  simp only [transportInterpretation_apply, primitiveHorizontal_apply,
    primitiveIdentity_apply, cast_eq]
  rfl

/-- Theorem 7.7: the typed source-unit law for the entire raw record. -/
theorem primitiveHorizontal_comp_id (H : PrimitiveModelMap i A B) :
    transportInterpretation (Interpretation.comp_id i)
      (primitiveHorizontal (primitiveIdentity A) H) = H := by
  apply PrimitiveModelMap.ext
  exact primitiveHorizontal_comp_id_apply H

/-- Theorem 7.7: inserting the target identity recovers every original
carrier value after the existing interpretation unit comparison. -/
theorem primitiveHorizontal_id_comp_apply (H : PrimitiveModelMap i A B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (transportInterpretation (Interpretation.id_comp i)
      (primitiveHorizontal H (primitiveIdentity B))).onSort s x = H.onSort s x := by
  simp only [transportInterpretation_apply, primitiveHorizontal_apply,
    primitiveIdentity_apply, cast_eq]

/-- Theorem 7.7: the typed target-unit law for the entire raw record. -/
theorem primitiveHorizontal_id_comp (H : PrimitiveModelMap i A B) :
    transportInterpretation (Interpretation.id_comp i)
      (primitiveHorizontal H (primitiveIdentity B)) = H := by
  apply PrimitiveModelMap.ext
  exact primitiveHorizontal_id_comp_apply H

/-- Theorem 7.7: three-stage composition retains the original nested
carrier formula under the actual interpretation associativity comparison. -/
theorem primitiveHorizontal_assoc_apply (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) (L : PrimitiveModelMap k C D)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (transportInterpretation (Interpretation.comp_assoc k j i)
      (primitiveHorizontal (primitiveHorizontal H K) L)).onSort s x =
      L.onSort (j.onSort (i.onSort s)) (K.onSort (i.onSort s) (H.onSort s x)) := by
  simp only [transportInterpretation_apply, primitiveHorizontal_apply, cast_eq]
  rfl

/-- Theorem 7.7: the two raw three-stage composites agree after transport
along `Interpretation.comp_assoc`, with all endpoint models independent. -/
theorem primitiveHorizontal_assoc (H : PrimitiveModelMap i A B)
    (K : PrimitiveModelMap j B C) (L : PrimitiveModelMap k C D) :
    transportInterpretation (Interpretation.comp_assoc k j i)
      (primitiveHorizontal (primitiveHorizontal H K) L) =
      primitiveHorizontal H (primitiveHorizontal K L) := by
  apply PrimitiveModelMap.ext
  intro s x
  exact primitiveHorizontal_assoc_apply H K L s x

end SHIGURE.SemanticChanges
