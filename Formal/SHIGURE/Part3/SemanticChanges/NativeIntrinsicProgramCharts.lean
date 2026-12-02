import Formal.SHIGURE.Part3.SemanticChanges.IntrinsicPrimitivePrograms
import Formal.SHIGURE.Part3.SemanticChanges.NativeCanonicalPrimitiveComparisons
import Formal.SHIGURE.Part3.SemanticChanges.NativeGuardedProgramExamples

/-!
# Ordered input coordinates for the native singleton probes

The native tensor is the Cartesian product. Updating the ordered word by
one position pairs the head with the recursively formed tail, and the
original input presentation sends it to the Part I assignment. Probes
that twist a coordinate can still be jointly detecting, but the genuine
chart rejects their altered projection.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open CanonicalPrimitive

/-- The singleton stage copies its unique point and discards it to the unit. -/
private def unitStage : @Intrinsic.Comonoid (Type u) _ _ (PUnit.{u+1} : Type u) where
  counit := 𝟙 _
  comul := ↾fun z => (z, z)
  counit_comul := rfl
  comul_counit := rfl
  comul_assoc := rfl

/-- The native quotient comparison acts identically on all native assignments. -/
private theorem comparison_id (T : Theory.{u}) (B : Model T) (Γ : List T.signature.SortType) :
    ((rule T).inputComparison Γ).app B.obj.carrier = 𝟙 (Assignment B.obj.carrier Γ) := by
  cases Γ with
  | nil =>
    apply ConcreteCategory.hom_ext (C := Type u)
    intro e
    exact (Assignment.eq_empty e).symm
  | cons s Γ =>
    cases Γ with
    | nil =>
      apply ConcreteCategory.hom_ext (C := Type u)
      intro e
      apply Assignment.ext
      intro a i
      cases i with
      | here => rfl
      | there j => exact nomatch j
    | cons _ _ => rfl

/-- Evaluating the recursively assembled ordered word at the singleton
gives the literal assignment to its original variables. -/
private theorem ordered_read {T : Theory.{u}} (B : Model T) (P : (programInputPoints T).Probe) :
    ∀ (Γ : List T.signature.SortType) (x : ActualPrimitivePredicate.Tuple (programInputPoints T) B P Γ)
      (z : PUnit.{u+1}),
      ((Intrinsic.probeWord (r := rule T) (B := B) unitStage Γ x) ≫
        (orderedFullInput (rule T) B.obj.carrier Γ).inv) z =
        (ActualPrimitivePredicate.point (programInputPoints T) B x) z := by
  intro Γ
  induction Γ with
  | nil =>
    intro x z
    exact (Assignment.eq_empty _).trans (Assignment.eq_empty _).symm
  | cons s Γ ih =>
    intro x z
    apply Assignment.ext
    intro a i
    cases i with
    | here => rfl
    | there j =>
      exact congrArg (fun e : Assignment B.obj.carrier Γ => e j)
        (ih (fun i => x ⟨i.1, .there i.2⟩) z)

/-- The native singleton probe respects the actual ordered word, its unary
coordinate, and permutation, copying and deletion at the testing stage. -/
def orderedProgramChart {T : Theory.{u}} (B : Model T) :
    Intrinsic.ProbeChart (rule T) B (programInputPoints T) where
  stage _ := unitStage
  symmetry := inferInstanceAs (SymmetricCategory (Type u))
  commutative _ := rfl
  ordered P Γ x := by
    unfold orderedInputPresentation
    have e : ((rule T).inputComparison Γ).app ((rule T).carrier B) = 𝟙 _ := comparison_id T B Γ
    rw [e, Category.comp_id]
    apply ConcreteCategory.hom_ext (C := Type u)
    exact ordered_read B P Γ x
  unary _ _ _ := rfl

/-- Native Part I evaluation supplies the five intrinsic meanings of any
actual interpretation with their original values and predicate domains. -/
noncomputable def intrinsicPrograms {S T : Theory.{u}} (i : Interpretation S T) (B : Model T) :
    IntrinsicProgramRealization (rule T) i B :=
  IntrinsicProgramRealization.ofProbed (programRealization i B) (orderedProgramChart B)

namespace TwistedChart

/-- Reversing the Boolean stage before reading every entry still gives a
jointly detecting family. Constant assignments witness detection. -/
def tests (T : Theory.{0}) : StructureInputPoints (rule T) where
  Probe := Cat.of (Discrete PUnit.{1})
  probe := (Functor.const _).obj (Bool : Type)
  tuplePoint _ _ _ x := ↾fun z => ⟨fun {s} i => x ⟨s, i⟩ (!z)⟩
  tuplePoint_map _ _ {A B} f p := rfl
  tuplePoint_restrict _ _ _ _ := rfl
  tuplePoint_ext Γ A {Y f g} h := by
    apply ConcreteCategory.hom_ext (C := Type)
    intro e
    change Assignment A Γ at e
    exact ConcreteCategory.congr_hom (C := Type)
      (h ⟨PUnit.unit⟩ (fun i => ↾fun _ => e i.2)) false

/-- The actual Boolean carrier detects the false coordinate. A coherent
chart must send this singleton assignment to itself at the false stage. -/
theorem no_chart : ¬ Nonempty (Intrinsic.ProbeChart (rule GuardedExamples.theory)
    GuardedExamples.model (tests GuardedExamples.theory)) := by
  let x : ActualPrimitivePredicate.Tuple (tests GuardedExamples.theory)
      GuardedExamples.model ⟨PUnit.unit⟩ [()] := fun _ => ↾fun z => z
  apply Intrinsic.no_chart_of_unary (tests := tests GuardedExamples.theory)
    (B := GuardedExamples.model) ⟨PUnit.unit⟩ () x
  intro e
  have bad := ConcreteCategory.congr_hom (C := Type) e false
  change true = false at bad
  cases bad

end TwistedChart

end SHIGURE.SemanticChanges.NativeCartesian
