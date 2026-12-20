import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentLocality
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentEquivalence
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Rules

/-! # Prescribed diagrams inside the admissible record family

## Implementation notes

The trivialization on the fixed declarations comes before the endpoint
mark in the definition of `fixedRule`. Descend it as an independent marked
record. The second mark will then use the induced naturality square on
the chosen endpoint of the actual admissible records.
-/

noncomputable section

namespace SHIGURE.SolutionFamily.FixedDescent

open CategoryTheory CategoryTheory.Limits ConstrainedChanges EvaluatedDescent

variable {S S' : RuleShape} {H : RuleData S} {H' : RuleData S'}
  [Groupoid (H.Data S.outputType)] [Groupoid (H'.Data S'.outputType)]
  {P : AdmissibleData H} {Q : AdmissibleData H'}
  {r : H.Data S.outputType ⥤ H'.Data S'.outputType}
  (h : Local r (P S.outputType) (Q S'.outputType))
  {K D D' : Type*} [Category K] [Category D] [Category D']
  {F : AdmissibleGroupoid H P ⥤ K ⥤ D} {G : AdmissibleGroupoid H' Q ⥤ K ⥤ D'}
  {d : K ⥤ D} {d' : K ⥤ D'} {W : (K ⥤ D) ⥤ K ⥤ D'}
  (w : h.allowed ⋙ G ≅ F ⋙ W) (θ : W.obj d ≅ d')
  {M N : Type*} [Category M] [Category N]
  {E : AdmissibleGroupoid H P ⥤ M} {E' : AdmissibleGroupoid H' Q ⥤ N}
  {T : M ⥤ N} (e : h.allowed ⋙ E' ≅ E ⋙ T)

/-- Restrict the admissible record with its entire fixed diagram identification. -/
abbrev restrict : EndpointFiber F d ⥤ EndpointFiber G d' :=
  MarkedDescent.restrict w θ

/-- On the fixed part the prescribed identification and both comparison
isomorphisms occur in the order of the endpoint equation. -/
theorem fixed_mark (c : EndpointFiber F d) :
    ((restrict h w θ).obj c).iso.hom = w.hom.app c.fst ≫ W.map c.iso.hom ≫ θ.hom :=
  MarkedDescent.local_mark w θ c

/-- Definition 10.7 on the original records suffices for descent with the
fixed diagram, using full faithfulness on diagram comparisons. -/
theorem effective [W.Full] [W.Faithful] : (restrict h w θ).IsEquivalence := by
  letI := h.effective
  exact MarkedDescent.isEquivalence w θ

/-- Endpoint comparison after attaching the independent fixed-part mark.
The chosen endpoint can be either leg of the underlying change. -/
def square :
    restrict h w θ ⋙ (CategoricalPullback.π₁ G ((Functor.const (Discrete PUnit.{1})).obj d') ⋙ E') ≅
      (CategoricalPullback.π₁ F ((Functor.const (Discrete PUnit.{1})).obj d) ⋙ E) ⋙ T :=
  Functor.isoWhiskerLeft (CategoricalPullback.π₁ F
    ((Functor.const (Discrete PUnit.{1})).obj d)) e

/-- Prescribing an endpoint does not alter the fixed diagram condition on
any arrow of admissible records. -/
theorem comparison {c c' : EndpointFiber F d} (g : c ⟶ c') (i : K) :
    (G.map ((restrict h w θ).map g).fst).app i ≫
      ((restrict h w θ).obj c').iso.hom.app i = ((restrict h w θ).obj c).iso.hom.app i :=
  NatTrans.congr_app (endpointFiber_hom_condition G d' ((restrict h w θ).map g)) i

end SHIGURE.SolutionFamily.FixedDescent
