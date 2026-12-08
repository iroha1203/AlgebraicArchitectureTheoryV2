import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedLocalAdmission

/-!
# Admissible completion of the raw diagram on observable fixed fibers

## Implementation notes

Setting 7.1 requires scalar extension of actual specified models, including their
partial values. For a single ambient diagram, extend its admissible partial slots
as written. Supply the zero submodule and zero value only at slots unavailable to
every actual retained source model. The retained-data equality below justifies
using this auxiliary diagram, and the subsequent support condition remembers the
original source.

Extending every raw partial value directly is unavailable. Its extended value need
not annihilate the kernel of the extended domain inclusion. Restricting the ambient
diagram to globally admissible inputs would lose allowable models whose support
avoids other slots.
-/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization

variable {R : Type u} [CommRing R]

/-- Universal injectivity of a submodule inclusion is reflected by an input reindexing equivalence. -/
private theorem admitted_of_comap {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) (D : Submodule R Y)
    (admitted : UniversallyInjective (D.comap e.toLinearMap).subtype) :
    UniversallyInjective D.subtype := by
  intro S _ _ x y same
  let q := (e.ofSubmodule' D).baseChange R S _ _
  have square : D.subtype.comp (e.ofSubmodule' D).toLinearMap =
      e.toLinearMap.comp (D.comap e.toLinearMap).subtype :=
    LinearMap.ext fun _ => rfl
  have extended := congrArg (fun m : D.comap e.toLinearMap →ₗ[R] Y => m.baseChange S) square
  simp only [LinearMap.baseChange_comp] at extended
  have commute z : D.subtype.baseChange S (q z) =
      e.toLinearMap.baseChange S ((D.comap e.toLinearMap).subtype.baseChange S z) :=
    DFunLike.congr_fun extended z
  apply q.symm.injective
  apply admitted S
  apply (e.baseChange R S _ _).injective
  change e.toLinearMap.baseChange S ((D.comap e.toLinearMap).subtype.baseChange S (q.symm x)) =
      e.toLinearMap.baseChange S ((D.comap e.toLinearMap).subtype.baseChange S (q.symm y))
  rw [← commute, ← commute, q.apply_symm_apply, q.apply_symm_apply]
  exact same

/-- A partial operation bundles an input submodule with the value map defined on it. -/
private abbrev PartialSlot (X Y : Type u) [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] := Σ D : Submodule R X, D →ₗ[R] Y

/-- Keep an admissible slot verbatim and supply the zero operation for an unavailable slot. -/
private def completeSlot {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (p : PartialSlot (R := R) X Y) : PartialSlot (R := R) X Y := by
  classical
  exact if UniversallyInjective p.1.subtype then p else ⟨⊥, 0⟩

/-- The completed domain inclusion stays injective under every scalar extension. -/
private theorem completeSlot_admitted {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (p : PartialSlot (R := R) X Y) :
    UniversallyInjective (completeSlot p).1.subtype := by
  classical
  by_cases admitted : UniversallyInjective p.1.subtype
  · rw [completeSlot, if_pos admitted]
    exact admitted
  · rw [completeSlot, if_neg admitted]
    exact universallyInjective_of_retraction _ 0
      (LinearMap.ext fun x => Subtype.ext (show x.val = 0 from x.property).symm)

/-- Read a partial slot along the input reindexing and the prescribed output change. -/
private def pullSlot {X Y V W : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : X ≃ₗ[R] Y) (out : V →ₗ[R] W)
    (p : PartialSlot (R := R) Y V) : PartialSlot (R := R) X W :=
  ⟨p.1.comap e.toLinearMap, out.comp (p.2.comp
    ((e.toLinearMap.comp (p.1.comap e.toLinearMap).subtype).codRestrict p.1 (fun z => z.property)))⟩

/-- Equality of entire slots identifies their values on the same underlying input. -/
private theorem slot_value_eq {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {p q : PartialSlot (R := R) X Y} (same : p = q)
    (a : p.1) (b : q.1) (input : a.val = b.val) : p.2 a = q.2 b := by
  cases same
  exact congrArg p.2 (Subtype.ext input)

variable {k : Type u} [CommRing k] {K : Signature.{u}} (R₀ : CommAlgCat.{u} k)

/-- Complete every unqualified partial slot by the zero domain. Every other raw
primitive, including the entire value on each universally injective domain, is retained. -/
def complete (A : TensorDomainStructure.Diagrams R₀ K) : AdmissibleDiagrams R₀ K :=
  ⟨{ toTensorStructure := A.toTensorStructure
     rel := A.rel
     dom p := (completeSlot ⟨A.dom p, A.partialValue p⟩).1
     partialValue p := (completeSlot ⟨A.dom p, A.partialValue p⟩).2 },
    fun p => completeSlot_admitted ⟨A.dom p, A.partialValue p⟩⟩

/-- The generated global coefficient diagram is the native extension of the completed diagram. -/
def coefficientImage {S : CommAlgCat.{u} k} (b : R₀ ⟶ S)
    (A : TensorDomainStructure.Diagrams R₀ K) : TensorDomainStructure.Diagrams S K :=
  ((admissibleDataChange b).obj (complete R₀ A)).obj

/-- Every restriction that is already admissible has exactly the same raw
carriers, operations, quantities, relations, domains and values after completion. -/
theorem pullback_complete {L : Signature.{u}} (i : SpecifiedDomainSubstitution R₀ L K)
    (A : TensorDomainStructure.Diagrams R₀ K)
    (admitted : (domainStructure i A).AdmitsBaseChange) :
    domainStructure i (complete R₀ A).obj = domainStructure i A := by
  classical
  let B := (complete R₀ A).obj
  let old := domainStructure i A
  let new := domainStructure i B
  have slots (p : L.Partial) :
      (⟨new.dom p, new.partialValue p⟩ :
        PartialSlot (R := R₀) (InputTensor R₀ old.carrier (L.partialArity p).inputs)
          (old.carrier (L.partialArity p).output)) =
        ⟨old.dom p, old.partialValue p⟩ := by
    let e := domainInputs A.toTensorStructure i.onSort _ _ (i.partialInputs p)
    let out := (eqToIso (congrArg A.carrier (i.partialOutput p).symm)).hom.hom
    let slot : PartialSlot (R := R₀) _ _ := ⟨A.dom (i.partialOp p), A.partialValue (i.partialOp p)⟩
    have good := admitted_of_comap e slot.1 (admitted p)
    change pullSlot e out (completeSlot slot) = pullSlot e out slot
    rw [completeSlot, if_pos good]
  have domains : new.dom = old.dom := funext fun p => congrArg Sigma.fst (slots p)
  refine domainData_ext rfl HEq.rfl (heq_of_eq domains) ?_
  exact domainValues_heq domains (fun p => slot_value_eq (slots p))

/-- The exact original retained datum is recovered from the completion at every
index admitting an original fixed model. The original raw diagram and model supply all inputs. -/
theorem retainedData_complete_of_model {J : Type j} [Category.{h} J]
    (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
    (names : ∀ i, Subsignature K (A.presentation i).signature)
    (raw : TensorDomainStructure.Diagrams R₀ K) (i : J)
    (X : FixedRetained.Models A U names R₀ raw i) :
    RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) R₀ (complete R₀ raw).obj =
      RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
        (names i) (U.val i) R₀ raw :=
  pullback_complete R₀ _ raw (FixedRetained.RawLocal.local_admission A U names R₀ raw i X)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
