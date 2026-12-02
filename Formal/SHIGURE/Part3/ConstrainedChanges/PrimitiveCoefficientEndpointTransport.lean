import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientReadoutTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveOutputRuleFamily

/-!
# Lifting coefficient comparisons of the actual primitive records

The coefficient comparison of an untested diagram has two primitive endpoint
isomorphisms. Law proofs from the same permitted output lift them to models.
Their action on every comparison and their compatibility with the model state
are inherited from the raw square and the given coefficient functors.
-/

open CategoryTheory
open SHIGURE.SemanticChanges

universe b hb w hw

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientReadoutTransport

variable {B : Type b} [Category.{hb} B]
  {W : Pseudofunctor (LocallyDiscrete B) Cat.{hw,w}}
  (P : W.ObjectProperty) [P.IsClosedUnderMapObj]

section Records

open PrimitiveRecords PrimitiveOutputRules PrimitiveCoefficientDiagrams
open PrimitiveCoefficientReadout

universe k l hk hl c hc j hj z

variable {C : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}} {p : FamilyComparison W C}
  {K : B → Cat.{hk,k}} {L : B → Cat.{hl,l}}
  {s : ∀ a, K a ⥤ W.obj ⟨a⟩} {t : ∀ a, L a ⥤ W.obj ⟨a⟩}
  {J : ∀ a, Decorations.{_,_,_,_,_,_,j,hj} (s a ⋙ p.app a) (t a ⋙ p.app a)}
  {G : Shape.{z}} {aux : B → G.Aux → Type (max k l hc j)}
  (O : ∀ a, Operations G (Raw (J a)) (aux a))
  (pres extra : ∀ a, Raw (J a) → Prop) (auxGood : ∀ a i, Set (aux a i))

/-- The output predicate reads the Laws and primitive preservation of the actual output record. -/
abbrev coefficientPredicates (a : B) : AdmissibleData (O a).rules :=
  (O a).predicates (Q (tests (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a) (extra a))) (auxGood a)

variable {P O pres extra auxGood}
  (A : RuleRecordTransport (coefficientPredicates P O pres extra auxGood))
  (β : RawDiagramTransport W C p A.toRaw (fun a => rawDiagram (s a) (t a) (p.app a) (J a)))
  [∀ a, (p.app a).Faithful]
  (lift : ∀ a, PointwiseLift (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a))

/-- Read the actual lifted state of each independently permitted record in the lawful coefficient family. -/
noncomputable abbrev readout (a : B) :
    (semanticRuleFamily A).obj ⟨a⟩ ⥤ ChangeGroupoid (P.fullsubcategory.obj ⟨a⟩) :=
  changes (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a) (extra a) (lift a)

/-- The source comparison lifts its original primitive square to lawful structures.
Its coherence is checked on the source maps of the same raw records. -/
noncomputable def sourceTransport : EndpointTransport (semanticRuleFamily A) P.fullsubcategory
    (leftEndpoint (semanticRuleFamily A) P.fullsubcategory (readout A lift)) where
  iso f x := ObjectProperty.isoMk _ (β.sourceIso f x.obj)
  naturality f := by
    intro x y g
    apply ObjectProperty.hom_ext
    exact β.source_naturality f g.hom
  unit a x := by
    apply ObjectProperty.hom_ext
    exact β.source_unit a x.obj
  composition f g x := by
    apply ObjectProperty.hom_ext
    exact β.source_composition f g x.obj

/-- The target comparison lifts the target component of the raw square, including its unit and compositor. -/
noncomputable def targetTransport : EndpointTransport (semanticRuleFamily A) P.fullsubcategory
    (rightEndpoint (semanticRuleFamily A) P.fullsubcategory (readout A lift)) where
  iso f x := ObjectProperty.isoMk _ (β.targetIso f x.obj)
  naturality f := by
    intro x y g
    apply ObjectProperty.hom_ext
    exact β.target_naturality f g.hom
  unit a x := by
    apply ObjectProperty.hom_ext
    exact β.target_unit a x.obj
  composition f g x := by
    apply ObjectProperty.hom_ext
    exact β.target_composition f g x.obj

/-- Coefficient change of the lawful state commutes with both lifted endpoints because the
same carrier states already commute in the raw primitive diagram after its display comparison. -/
theorem modelStateSquare : StateSquare (semanticRuleFamily A) P.fullsubcategory
    (readout A lift) (sourceTransport A β lift) (targetTransport A β lift) := by
  intro a b f x
  let y := ((semanticRuleFamily A).map f.toLoc).toFunctor.obj x
  apply ObjectProperty.hom_ext
  exact square_of_display (p.app a) (p.app b) (W.map f.toLoc).toFunctor (C.map f.toLoc).toFunctor
    (p.naturality f) (β.sourceIso f x.obj).hom (β.targetIso f x.obj).hom
    (((readout A lift a).obj x).of.hom).hom (((readout A lift b).obj y).of.hom).hom _ _
    (changes_state (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a) (extra a) (lift a) x)
    (changes_state (s b) (t b) (p.app b) (J b) (P.prop ⟨b⟩) (pres b) (extra b) (lift b) y)
    (β.stateSquare f x.obj)

end Records

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientReadoutTransport
