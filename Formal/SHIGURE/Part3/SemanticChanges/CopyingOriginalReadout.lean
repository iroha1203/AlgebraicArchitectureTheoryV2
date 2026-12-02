import Formal.SHIGURE.Part3.SemanticChanges.CopyingOriginalEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.CopyingInputProfiles
import Formal.SHIGURE.Part3.SemanticChanges.SelectedOriginalPrograms
import Formal.SHIGURE.Part3.SemanticChanges.OriginalStageEquations

/-!
# Copying computations on the original source profiles

The specified input correspondence retypes the sections at their original
positions. The computed replacement graph on each generalized input agrees
with the two actual legs of the Part II copying pullback.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingPrograms

open ProgramTerm OriginalProgram CanonicalPrimitive

variable {S : Scheme.{u}} {sig : Signature.{u}}

private theorem total_stage_iff {F G Z : Copying.ZariskiSheaf S} (f : F ⟶ G) (x : Z ⟶ F) (y : Z ⟶ G) :
    StageGraph (MonoOver.mk (𝟙 F)) f x y ↔ ∀ U z, f.val.app U (x.val.app U z) = y.val.app U z := by
  constructor
  · rintro ⟨k, hk, hy⟩ U z
    have eq : k = x := by simpa only [Category.comp_id] using hk
    subst k
    exact congrArg (fun g : Z ⟶ G => g.val.app U z) hy
  · intro h
    refine ⟨x, Category.comp_id _, ?_⟩
    apply Sheaf.Hom.ext
    ext U z
    exact h U z

/-- The original span at a sheaf stage is precisely its primitive computation
on every section, including the displayed domain of a partial declaration. -/
theorem actual_sections (A : SheafStructure sig (Scheme.zariskiTopology.over S)) (op : Operation sig)
    {Z : Copying.ZariskiSheaf S} (x : Z ⟶ sheafTuple A.carrier op.arity.inputs)
    (y : Z ⟶ A.carrier op.arity.output) :
    let p := actualHead (Copying.copyingStructureRule sig S) A op
    StageGraph p.dom p.val x y ↔ ∀ U z, (A.sections U).Graph op (x.val.app U z) (y.val.app U z) := by
  cases op with
  | total f => simpa only [Structure.graph_total_iff] using total_stage_iff (A.total f) x y
  | quantity q => simpa only [Structure.graph_quantity_iff] using total_stage_iff (A.quantity q) x y
  | partialOp p =>
    dsimp only
    constructor
    · rintro ⟨k, rfl, rfl⟩ U z
      exact ((A.sections U).graph_partial_iff p _ _).mpr ⟨(k.val.app U z).property, rfl⟩
    · intro h
      have point (U : (Over S)ᵒᵖ) (z : Z.val.obj U) := ((A.sections U).graph_partial_iff p _ _).mp (h U z)
      have hd : sectionSieve (A.partialDomain p) x := fun U z => (point U z).choose
      obtain ⟨k, hk⟩ := (sectionPresentation (A.partialDomain p)).factor x hd
      refine ⟨k, hk, ?_⟩
      apply Sheaf.Hom.ext
      ext U z
      have eq : (k.val.app U z).val = x.val.app U z :=
        congrArg (fun g : Z ⟶ sheafTuple A.carrier _ => g.val.app U z) hk
      have subeq : k.val.app U z = ⟨x.val.app U z, (point U z).choose⟩ := Subtype.ext eq
      change (A.partialValue p).val.app U (k.val.app U z) = _
      rw [subeq]
      exact (point U z).choose_spec

variable {E T : Theory.{u}} (i : Interpretation E T) (B : CopyingTheory.Models T S)

/-- The input correspondence of the chosen copying model preserves each original position. -/
def sourceContexts : SelectedOriginal.Contexts (r₀ := Copying.copyingStructureRule E.signature S) i.onSort B.obj rfl
    (algebra B.obj) := fun Γ => some ⟨Copying.renameTuple i.onSort B.obj.carrier Γ,
      sourceWord_renameTuple i.onSort B.obj Γ⟩

/-- Evaluate the translated operation on the original tuple sheaf of the source declaration. -/
def sourceStages (op : Operation E.signature) :=
  graphStages B.obj (B.obj.interpretFormula (i.translation.operation op).graph)
    (graph_functional B (i.translation.operation op)) (Copying.renameTuple i.onSort B.obj.carrier op.arity.inputs)

/-- The selected operation is available and computes the original sheaf graph on the source tuple. -/
theorem operation_reads (op : Operation E.signature) :
    SelectedOriginal.operation i (sourceContexts i B) op = some (sourceStages i B op) := by
  let c : SelectedOriginal.SourceContext i.onSort B.obj
      (r₀ := Copying.copyingStructureRule E.signature S) rfl (algebra B.obj) op.arity.inputs :=
    ⟨Copying.renameTuple i.onSort B.obj.carrier _, sourceWord_renameTuple i.onSort B.obj _⟩
  change ((algebra B.obj).readTerm (epi := inferInstance) c (i.translation.operation op)).map _ = _
  rw [read_term]
  rfl

/-- The selected formula reads the actual satisfaction subsheaf in source coordinates. -/
theorem formula_reads {Γ : List E.signature.SortType} (φ : Formula T.signature (Γ.map i.onSort)) :
    SelectedOriginal.formula (sourceContexts i B) φ = some (sectionSieve (CopyingTheory.predicate i B φ)) := by
  let c : SelectedOriginal.SourceContext i.onSort B.obj
      (r₀ := Copying.copyingStructureRule E.signature S) rfl (algebra B.obj) Γ :=
    ⟨Copying.renameTuple i.onSort B.obj.carrier _, sourceWord_renameTuple i.onSort B.obj _⟩
  change ((algebra B.obj).readFormula (epi := inferInstance) c φ).map _ = _
  rw [read_formula]
  apply congrArg some
  ext Z x
  rfl

/-- Every original translation root of the selected interpretation is available
on this admitted copying model. -/
theorem formed : SelectedOriginal.Formed i (sourceContexts i B) where
  total f := by rw [operation_reads]; rfl
  quantity q := by rw [operation_reads]; rfl
  partialOp p := by rw [operation_reads]; rfl
  relation j := by unfold SelectedOriginal.relation; rw [formula_reads]; rfl
  guard p := by unfold SelectedOriginal.guard; rw [formula_reads]; rfl

/-- The target expression at the actual source input computes the full graph of the
independently defined copying pullback at all generalized inputs. -/
theorem source_stages_iff (op : Operation E.signature)
    {Z : Copying.ZariskiSheaf S} (x : Z ⟶ sheafTuple (B.obj.carrier ∘ i.onSort) op.arity.inputs)
    (y : Z ⟶ B.obj.carrier (i.onSort op.arity.output)) :
    let p := actualHead (Copying.copyingStructureRule E.signature S) (CopyingTheory.structurePullback i B) op
    (sourceStages i B op).holds x y ↔ StageGraph p.dom p.val x y := by
  dsimp only
  have hs := actual_sections (CopyingTheory.structurePullback i B) op x y
  dsimp only at hs
  rw [hs]
  exact ⟨fun h U z => (CopyingTheory.pullback_graph_iff i B op U _ _).mpr (h U z),
    fun h U z => (CopyingTheory.pullback_graph_iff i B op U _ _).mp (h U z)⟩

/-- The copying guard and the independently calculated term domain agree on every source input. -/
theorem source_guard_domain (p : E.signature.Partial) :
    sectionSieve (CopyingTheory.predicate i B (i.translation.partialDomain p)) =
      (sourceStages i B (.partialOp p)).domain := by
  ext Z x
  let m := sectionPresentation (CopyingTheory.predicate i B (i.translation.partialDomain p))
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := m.factor x hx
    exact ⟨k ≫ (CopyingTheory.structurePullback i B).partialValue p,
      (source_stages_iff i B (.partialOp p) x _).mpr ⟨k, hk, rfl⟩⟩
  · rintro ⟨y, hy⟩
    obtain ⟨k, hk, _⟩ := (source_stages_iff i B (.partialOp p) x y).mp hy
    exact (m.mem_iff x).mpr ⟨k, hk⟩

/-- The selected guard and selected partial term have exactly the same generalized inputs. -/
theorem guards (p : E.signature.Partial) :
    (formed i B).stages.guard p = ((formed i B).stages.partialOp p).domain := by
  have h := (formed i B).reads
  have hg := Option.some.inj ((h.2.2.1 p).symm.trans (formula_reads i B (i.translation.partialDomain p)))
  have hp := Option.some.inj ((h.2.2.2.1 p).symm.trans (operation_reads i B (.partialOp p)))
  rw [hg, hp, source_guard_domain]

/-- The original constructor observations compute the independently defined model pullback
at the total, relation, partial and quantity declarations. -/
theorem computes : (formed i B).stages.Computes
    (primitiveAt (Copying.copyingStructureRule E.signature S) (CopyingTheory.structurePullback i B)) where
  total f := by
    have h := Option.some.inj (((formed i B).reads.1 f).symm.trans (operation_reads i B (.total f)))
    rw [h]
    exact (source_stages_iff i B (.total f) _ _).mpr ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  quantity q := by
    have h := Option.some.inj (((formed i B).reads.2.2.2.2 q).symm.trans (operation_reads i B (.quantity q)))
    rw [h]
    exact (source_stages_iff i B (.quantity q) _ _).mpr ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩
  relation j _ x := by
    have h := Option.some.inj (((formed i B).reads.2.1 j).symm.trans (formula_reads i B (i.translation.relation j)))
    rw [h]
    exact (sectionPresentation (CopyingTheory.predicate i B (i.translation.relation j))).mem_iff x
  partialOp p _ x y := by
    have h := Option.some.inj (((formed i B).reads.2.2.2.1 p).symm.trans (operation_reads i B (.partialOp p)))
    rw [h]
    exact source_stages_iff i B (.partialOp p) x y

/-- For independent copying models and prescribed reference components, the original
six equations single out exactly the same sheaf maps as the native pullback. -/
theorem sixEquations_iff_preserves (A : CopyingTheory.Models E S)
    (H : ∀ s, A.obj.carrier s ⟶ B.obj.carrier (i.onSort s)) {Name : Type*}
    (fixedSort : Name → E.signature.SortType)
    (fixedValue : ∀ j, A.obj.carrier (fixedSort j) ⟶ B.obj.carrier (i.onSort (fixedSort j)))
    (named : ∀ j, H (fixedSort j) = fixedValue j) :
    (formed i B).stages.SixEquations (primitiveAt (Copying.copyingStructureRule E.signature S) A.obj)
        H fixedSort fixedValue ↔
      (Copying.copyingStructureRule E.signature S).Preserves (A := A.obj) (B := CopyingTheory.structurePullback i B) H := by
  simpa only [eqToHom_refl, Category.comp_id] using (formed i B).stages.sixEquations_iff_preserves
    (A := A.obj) (B := CopyingTheory.structurePullback i B) rfl H fixedSort fixedValue named (computes i B) (guards i B)

end SHIGURE.SemanticChanges.CopyingPrograms
