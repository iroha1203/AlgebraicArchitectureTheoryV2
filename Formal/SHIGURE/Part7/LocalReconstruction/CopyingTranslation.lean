import Formal.SHIGURE.Part7.LocalReconstruction.CopyingRestriction
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveModelMaps
import Mathlib.CategoryTheory.HomCongr

/-! # Translated copying comparisons in finite graphs (Theorem 22.2a)

## Implementation notes

The two endpoint tables may use different theories. For a raw
interpretation, retype the carrier graphs and test the translated formulas
with the local clauses of the table presentation. Only the forward
implication is imposed for relation and domain entries. Construction 7.5
identifies the resulting comparisons with all arrows into the full
interpretation pullback, including noninvertible comparisons.
-/

namespace SHIGURE.Reconstruction.CopyingTables

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.Copying SheafTables SemanticChanges

universe u

noncomputable section

variable {X Y : Scheme.{u}} {S T W : Theory.{u}}

/-- Reindex a table model along a raw interpretation and retain the tested comparison maps. -/
def translate (i : Interpretation S T) (X : Scheme.{u}) : Models T X ⥤ Models S X :=
  ChangeTables.along (iso T X) (iso S X) (CopyingTheory.pullback i X)

/-- The raw identity interpretation induces the identity table functor. -/
theorem translate_id (S : Theory.{u}) (X : Scheme.{u}) :
    translate (Interpretation.identity S) X = 𝟭 _ := by
  rw [translate, CopyingTheory.pullback_identity]
  exact ChangeTables.along_id _

/-- Contravariance for arbitrary composable interpretations. -/
theorem translate_comp (i : Interpretation S T) (j : Interpretation T W) (X : Scheme.{u}) :
    translate j X ⋙ translate i X = translate (j.comp i) X := by
  rw [translate, translate, translate, ChangeTables.along_comp, CopyingTheory.pullback_composition]

/-- The same pullback is obtained from equivalent written interpretations. -/
theorem translate_equivalent (i j : Interpretation S T) (h : i.Equivalent j) (X : Scheme.{u}) :
    translate i X = translate j X := by
  rw [translate, translate, CopyingTheory.pullback_equivalent i j h]

/-- The translation square agrees with the actual copying coefficient square. -/
theorem translate_pull (i : Interpretation S T) (f : Y ⟶ X) :
    translate i X ⋙ pull S f = pull T f ⋙ translate i Y :=
  (ChangeTables.along_comp (iso T X) (iso S X) (iso S Y)
    (CopyingTheory.pullback i X) (restrictCopyingCoefficients S f)).trans
    ((congrArg (ChangeTables.along (iso T X) (iso S Y))
      (CopyingTheory.coefficient_square i f)).trans
      (ChangeTables.along_comp (iso T X) (iso T Y) (iso S Y)
        (restrictCopyingCoefficients T f) (CopyingTheory.pullback i Y)).symm)

variable (i : Interpretation S T) (A : Models S X) (B : Models T X)

/-- A translated family of natural carrier graphs at independent endpoints. -/
abbrev Graphs := ∀ s, SheafGraph (A.obj.carrier s) (B.obj.carrier (i.onSort s))

/-- Assemble the unique carrier outputs before testing the preservation equations. -/
def carriers : Graphs i A B ≃
    CopyingTheory.CarrierMaps i ((assembly S X).obj A) ((assembly T X).obj B) :=
  Equiv.piCongrRight fun _ => (SheafGraph.equiv _ _).symm

/-- The target predicate evaluated on the retyped input sections. -/
def translatedPredicate {Γ : List S.signature.SortType} (p : Formula T.signature (Γ.map i.onSort))
    (U : (Over X)ᵒᵖ) (x : (sheafTuple (B.obj.carrier ∘ i.onSort) Γ).val.obj U) : Prop :=
  B.obj.formula p U ((renameTuple i.onSort B.obj.carrier Γ).val.app U x)

/-- The translated operation graph, evaluated in the recovered table logic. -/
def translatedGraph (t : Operation S.signature) (U : (Over X)ᵒᵖ)
    (x : (sheafTuple (B.obj.carrier ∘ i.onSort) t.arity.inputs).val.obj U)
    (y : (B.obj.carrier (i.onSort t.arity.output)).val.obj U) : Prop :=
  B.obj.formula (i.translation.operation t).graph U
    (Assignment.cons (X := fun s => (B.obj.carrier s).val.obj U) (s := i.onSort t.arity.output) y
      ((renameTuple i.onSort B.obj.carrier t.arity.inputs).val.app U x))

/-- The graph clause computes precisely the Part III translated graph. -/
theorem translatedGraph_iff (t : Operation S.signature) (U : (Over X)ᵒᵖ)
    (x : (sheafTuple (B.obj.carrier ∘ i.onSort) t.arity.inputs).val.obj U)
    (y : (B.obj.carrier (i.onSort t.arity.output)).val.obj U) :
    translatedGraph i B t U x y ↔ CopyingTheory.Graph i ((assembly T X).obj B) t U x y :=
  B.obj.formula_iff _ _ _

/-- The five independent preservation tests, including local truth in the translated
relations and domains. -/
structure Preserves (d : Graphs i A B) : Prop where
  /-- A total output supplies the output variable of the translated graph. -/
  total (t : S.signature.Total) (U : (Over X)ᵒᵖ)
      (x : A.obj.Sections (S.signature.totalArity t).inputs U) :
    translatedGraph i B (.total t) U ((sheafTupleMap (carriers i A B d) _).val.app U x)
      (SheafGraph.value (d _) U (SheafGraph.value (A.obj.total t) U x))
  /-- Relations are preserved in the forward direction. -/
  relation (r : S.signature.Rel) (U : (Over X)ᵒᵖ)
      (x : A.obj.Sections (S.signature.relInputs r) U) :
    Subtable.mem (A.obj.relation r) U x →
      translatedPredicate i B (i.translation.relation r) U
        ((sheafTupleMap (carriers i A B d) _).val.app U x)
  /-- Each defined argument maps into the translated domain. -/
  domain (p : S.signature.Partial) (U : (Over X)ᵒᵖ)
      (x : A.obj.Sections (S.signature.partialArity p).inputs U) :
    Subtable.mem (A.obj.domain p) U x →
      translatedPredicate i B (i.translation.partialDomain p) U
        ((sheafTupleMap (carriers i A B d) _).val.app U x)
  /-- The partial output supplies a graph witness on the source domain. -/
  value (p : S.signature.Partial) (U : (Over X)ᵒᵖ)
      (x : (Subtable.assemble (A.obj.domain p)).toSheaf.val.obj U) :
    translatedGraph i B (.partialOp p) U ((sheafTupleMap (carriers i A B d) _).val.app U x.val)
      (SheafGraph.value (d _) U (SheafGraph.value (A.obj.partialValue p) U x))
  /-- Marked quantities use the specified target sort. -/
  quantity (q : S.signature.Quantity) (U : (Over X)ᵒᵖ)
      (x : A.obj.Sections (S.signature.quantityArity q).inputs U) :
    translatedGraph i B (.quantity q) U ((sheafTupleMap (carriers i A B d) _).val.app U x)
      (SheafGraph.value (d _) U (SheafGraph.value (A.obj.quantity q) U x))

/-- The equations on table entries coincide with the translated primitive
equations for all semantic carrier maps. -/
theorem preserves_iff (d : Graphs i A B) :
    Preserves i A B d ↔ CopyingTheory.TranslatedPreserves i
      ((assembly S X).obj A) ((assembly T X).obj B) (carriers i A B d) := by
  constructor
  · intro h
    exact ⟨fun t U x => (translatedGraph_iff i B (.total t) U _ _).mp (h.total t U x),
      fun r U x hx => (B.obj.formula_iff _ _ _).mp (h.relation r U x hx),
      fun p U x hx => (B.obj.formula_iff _ _ _).mp (h.domain p U x hx),
      fun p U x => (translatedGraph_iff i B (.partialOp p) U _ _).mp (h.value p U x),
      fun q U x => (translatedGraph_iff i B (.quantity q) U _ _).mp (h.quantity q U x)⟩
  · intro h
    exact ⟨fun t U x => (translatedGraph_iff i B (.total t) U _ _).mpr (h.total t U x),
      fun r U _ hx => (B.obj.formula_iff _ _ _).mpr (h.relation r U hx),
      fun p U _ hx => (B.obj.formula_iff _ _ _).mpr (h.partialDomain p U hx),
      fun p U x => (translatedGraph_iff i B (.partialOp p) U _ _).mpr (h.partialValue p U x),
      fun q U x => (translatedGraph_iff i B (.quantity q) U _ _).mpr (h.quantity q U x)⟩

/-- The independent graph input over an interpretation. -/
abbrev Comparison := {d : Graphs i A B // Preserves i A B d}

/-- Comparison with the actual translated primitive map construction. -/
def primitiveEquiv : Comparison i A B ≃
    CopyingTheory.PrimitiveModelMap i ((assembly S X).obj A) ((assembly T X).obj B) :=
  Equiv.subtypeEquiv (carriers i A B) (preserves_iff i A B)

/-- Theorem 22.2a and Theorem 7.6 for arbitrary, possibly noninvertible, model arrows. -/
def modelHomEquiv : Comparison i A B ≃
    ((assembly S X).obj A ⟶ (CopyingTheory.pullback i X).obj ((assembly T X).obj B)) :=
  (primitiveEquiv i A B).trans (CopyingTheory.PrimitiveModelMap.modelHomEquiv _ _ _)

/-- The recovered morphism still has precisely the initial singleton outputs. -/
theorem modelHomEquiv_onSort_apply (d : Comparison i A B) (s : S.signature.SortType) (U : (Over X)ᵒᵖ)
    (x : (A.obj.carrier s).val.obj U) :
    (((modelHomEquiv i A B d).hom.onSort s).val.app U x) = SheafGraph.value (d.val s) U x := rfl

/-- The local Hom into the reindexed endpoint is the same comparison type. -/
def localHomEquiv : Comparison i A B ≃ (A ⟶ (translate i X).obj B) :=
  let E := Cat.equivOfIso (iso S X)
  (modelHomEquiv i A B).trans
    (E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (E.counitIso.app A) (Iso.refl _)))

end

end SHIGURE.Reconstruction.CopyingTables
