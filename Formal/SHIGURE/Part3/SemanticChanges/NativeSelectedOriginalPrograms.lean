import Formal.SHIGURE.Part3.SemanticChanges.NativeOriginalEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.NativeSourceStagePrograms
import Formal.SHIGURE.Part3.SemanticChanges.SelectedOriginalPrograms

/-!
# Native source profiles of the selected interpretation

At each sort map the native realization fixes the original assignment
comparison independently of the interpretation and its terms. Evaluating
the selected replacement at its own source context then yields the actual
Part I graph or satisfaction locus. The pullback model provides the
separate comparison with the five resulting primitive families.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm CanonicalPrimitive

variable (S T : Theory.{u}) (σ : S.signature.SortType → T.signature.SortType) (B : Model T)

/-- Native source correspondence at a sort map, given by retyping the actual assignments. -/
def originalContextAt (Γ : List S.signature.SortType) :
    SelectedOriginal.SourceContext (r₀ := rule S) σ B rfl (originalAlgebra B) Γ :=
  let c := inputs S T σ
  ⟨(c.input Γ B.obj.carrier).hom, PrimitiveRuleFrame.targetIso_square c.sameFrame
    ((PrimitiveRuleFrame.cast_word c.sameFrame ((Γ.map σ).map B.obj.carrier)).trans
      (congrArg (orderedCarrierWord (rule S)) (List.map_map (f := σ) (g := B.obj.carrier) (l := Γ))))
    ((PrimitiveRuleFrame.cast_word c.sameFrame.symm (Γ.map (B.obj.carrier ∘ σ))).trans
      (congrArg (orderedCarrierWord (rule T)) (List.map_map (f := σ) (g := B.obj.carrier) (l := Γ)).symm))
    _ _ _ (c.ordered Γ B.obj.carrier)⟩

/-- The same native source correspondence serves all representatives at this sort map. -/
def originalContexts : SelectedOriginal.Contexts (r₀ := rule S) σ B rfl (originalAlgebra B) :=
  fun Γ => some (originalContextAt S T σ B Γ)

variable {S T} (i : Interpretation S T)

/-- On the actual source input the open algebra evaluates the literal translation term. -/
theorem original_sourceTerm {Γ : List S.signature.SortType} {s : S.signature.SortType}
    (t : Term T.signature (Γ.map i.onSort) (i.onSort s)) :
    SelectedOriginal.term (originalContexts S T i.onSort B) (Γ := Γ) (s := s) t =
      some (termAlong B (translatedInput i B Γ) t) := by
  change ((originalAlgebra B).readTerm (epi := inferInstance) (originalContextAt S T i.onSort B Γ) t).map _ = _
  rw [original_readTerm]
  rfl

/-- On the same actual source input the formula action evaluates its Part I satisfaction set. -/
theorem original_sourceFormula {Γ : List S.signature.SortType} (p : Formula T.signature (Γ.map i.onSort)) :
    SelectedOriginal.formula (originalContexts S T i.onSort B) (Γ := Γ) p =
      some (formulaAlong B (translatedInput i B Γ) p) := by
  change ((originalAlgebra B).readFormula (epi := inferInstance) (originalContextAt S T i.onSort B Γ) p).map _ = _
  rw [original_readFormula]
  rfl

/-- Every literal replacement of a native interpretation is available on its actual profile. -/
theorem originalFormed : SelectedOriginal.Formed i (originalContexts S T i.onSort B) where
  total _ := rfl
  quantity _ := rfl
  relation _ := rfl
  guard _ := rfl
  partialOp _ := rfl

/-- The original Part I operations and satisfaction sets on the native source assignments. -/
def nativeStageData : PrimitiveStageData (rule S) (B.obj.carrier ∘ i.onSort) where
  total f := termAlong B (translatedInput i B _) (i.translation.operation (.total f))
  quantity q := termAlong B (translatedInput i B _) (i.translation.operation (.quantity q))
  relation r := formulaAlong B (translatedInput i B _) (i.translation.relation r)
  guard p := formulaAlong B (translatedInput i B _) (i.translation.partialDomain p)
  partialOp p := termAlong B (translatedInput i B _) (i.translation.operation (.partialOp p))

/-- All five computed source readings coincide with the independent native semantics. -/
theorem original_stages_eq : (originalFormed B i).stages = nativeStageData B i := by
  let formed := originalFormed B i
  obtain ⟨ht, hr, hg, hp, hq⟩ := formed.reads
  change PrimitiveStageData.mk _ _ _ _ _ = PrimitiveStageData.mk _ _ _ _ _
  congr 1
  · funext f
    exact Option.some.inj ((ht f).symm.trans (original_sourceTerm B i _))
  · funext q
    exact Option.some.inj ((hq q).symm.trans (original_sourceTerm B i _))
  · funext r
    exact Option.some.inj ((hr r).symm.trans (original_sourceFormula B i _))
  · funext p
    exact Option.some.inj ((hg p).symm.trans (original_sourceFormula B i _))
  · funext p
    exact Option.some.inj ((hp p).symm.trans (original_sourceTerm B i _))

/-- The selected native guard is exactly the generalized domain of its selected partial term. -/
theorem original_guards (p : S.signature.Partial) :
    (originalFormed B i).stages.guard p = ((originalFormed B i).stages.partialOp p).domain := by
  rw [original_stages_eq]
  apply Sieve.ext
  intro Z x
  exact (guardedAlong_iff B ((programs i).partialValue p) (translatedInput i B _) x).symm

/-- The native subtype test is precisely all-stage factorization through its actual inclusion. -/
private theorem factors_subtype {X Z : Type u} (x : Z ⟶ X) (p : Set X) :
    ActualPrimitivePredicate.Factors x (predicateMono p) ↔ ∀ z, x z ∈ p :=
  ⟨fun ⟨k,hk⟩ z => (congrArg (fun g : Z ⟶ X => g z) hk) ▸ (k z).property,
    fun h => ⟨↾fun z => ⟨x z, h z⟩, rfl⟩⟩

/-- The separately given Part I pullback computes these same original stage meanings,
including all inputs and outputs of its actual partial primitive. -/
theorem original_computes : (originalFormed B i).stages.Computes
    (PrimitiveDiagram.reindex (rule S) (funext (carrierEq i B)) (primitiveAt (rule S) ((pullback i).obj B))) := by
  rw [original_stages_eq]
  exact {
    total := fun f x => (i.pullback_graph_iff B.obj B.property (.total f) x _).1
      (((i.pullbackModel B).obj.graph_total_iff f x _).2 rfl)
    quantity := fun q x => (i.pullback_graph_iff B.obj B.property (.quantity q) x _).1
      (((i.pullbackModel B).obj.graph_quantity_iff q x _).2 rfl)
    relation := fun r {Z} x => (translatedRelation_iff i B r x).trans (factors_subtype x _).symm
    partialOp := fun p {Z} x y => translatedPartial_graph_iff i B p x y }

end SHIGURE.SemanticChanges.NativeCartesian
