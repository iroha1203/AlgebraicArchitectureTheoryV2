import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedNestedFibers

/-! # The support from the original raw datum is preserved by pullback -/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization RetainedPointwise.Specified.RawPullbacks

variable {k : Type u} [CommRing k] {K : Signature.{u}} {P Q : Specified.Presentation k}

/-- On nested declaration contexts, admissibility of the original retained
datum restricts to the actual smaller named datum. -/
theorem retained_admission_nested (n : Subsignature K P.signature) {U V : Specified.Context P} (h : U ≤ V)
    (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
    (admitted : (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      n V R raw).AdmitsBaseChange) :
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      n U R raw).AdmitsBaseChange := by
  let D := RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) n V R raw
  let m := fixedNamesSubstitution (P := (rawContext n V).selected)
    (contextBetweenNames (FixedRetained.rawContext_mono n h)) R
  have native := domain_admits_baseChange m D admitted
  exact FixedRetained.nestedRetainedDatum n h R raw ▸ native

/-- On every supported original theory arrow, the source retained datum
inherits admissibility from the target retained datum. -/
theorem retained_admission_pullback (rep : Specified.Interpretation P Q)
    (n : Subsignature K P.signature) (m : Subsignature K Q.signature)
    (U : Specified.Context P) (V : Specified.Context Q) (support : Specified.Supported rep U V)
    (kept : ComparisonWitness ((rep.comp (RawShared.inclusion n)).program)
      (RawShared.inclusion m).program)
    (trees : ComparisonSupported kept (rawContext n U).total V.total)
    (relations : ∀ r, rep.relation (n.val.onRel r) = m.val.onRel r)
    (partials : ∀ p, rep.partialOp (n.val.onPartial p) = m.val.onPartial p)
    (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
    (admitted : (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      m V R raw).AdmitsBaseChange) :
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      n U R raw).AdmitsBaseChange := by
  let h := retained_shared_context_le rep n m U V support kept trees relations partials
  let D := RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K) m V R raw
  let n' := fixedNamesSubstitution (P := (rawContext m V).selected) (contextBetweenNames h) R
  have native := domain_admits_baseChange n' D admitted
  exact retained_data_along_raw_shared rep n m U V support kept trees relations partials R raw ▸ native

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
