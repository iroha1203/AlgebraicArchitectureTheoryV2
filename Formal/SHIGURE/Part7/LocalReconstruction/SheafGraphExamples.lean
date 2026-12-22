import Formal.SHIGURE.Part7.LocalReconstruction.SheafGraphs
import Formal.SHIGURE.Part2.Recovery.LocalDisjunction

/-! # Local disjunction and nonconstant outputs (Theorem 22.2a, mode 2)

## Implementation notes

We use the actual sheaf model of Definition 4.1 over the product spectrum.
The input is a singleton and the two output labels are the designated
values 0 and 1. A natural graph can choose different outputs on the two
clopen components. Testing only functions of native states would miss this
map. The last example records the corresponding object-level distinction
between simultaneous local splitting and global splitting.
-/

namespace SHIGURE.Reconstruction.SheafExamples

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying

universe u

noncomputable section

variable (k : Type u) [CommRing k]

/-- The section of the two-valued constant sheaf choosing different components. -/
def choice : LocallyConstant (productSpectrum k) (ULift.{u} Bool) :=
  LocallyConstant.map ULift.up (productChoice k)

/-- Pull back the chosen output to each test, independently of the input section. -/
def chooseMap :
    constantCarrier (productSpectrum k) PUnit.{u + 1} ⟶
      constantCarrier (productSpectrum k) (ULift.{u} Bool) :=
  ⟨{ app := fun U => ↾fun _ =>
       (choice k).comap ⟨U.unop.hom, U.unop.hom.continuous⟩
     naturality := by
       intro U V f
       ext x : 1
       apply LocallyConstant.ext
       intro p
       exact congrArg (fun g : V.unop.left ⟶ productSpectrum k => choice k (g p))
         (Over.w f.unop).symm }⟩

/-- The singleton-input graph on all finite samples of all tests. -/
def chooseGraph := SheafGraph.read (chooseMap k)

/-- The relative identity test of the product ring. -/
abbrev whole : (Over (productSpectrum k))ᵒᵖ :=
  op (Over.mk (𝟙 (productSpectrum k)))

/-- Unique output of the graph over the full coefficient test. -/
def answer : LocallyConstant (productSpectrum k) (ULift.{u} Bool) :=
  SheafGraph.value (chooseGraph k) (whole k) (LocallyConstant.const _ PUnit.unit)

/-- The compatible finite samples recover the original choice on the two components. -/
theorem answer_eq : answer k = choice k := by
  unfold answer chooseGraph
  rw [SheafGraph.value_read]
  exact LocallyConstant.ext fun _ => rfl

/-- Theorem 22.2a. The output satisfies the disjunction locally and neither
designated equality globally. Both tests use the original interpretation. -/
theorem local_disjunction [Nontrivial k] :
    let A := constantStructure (productSpectrum k) twoValueStructure
    let x : (sheafTuple A.carrier [PUnit.unit]).val.obj (whole k) :=
      ⟨fun | .here => answer k⟩
    x ∈ (A.interpretFormula twoValueLaw.conclusion).carrier.obj (whole k) ∧
      ∀ b, x ∉ (A.interpretFormula (equalDesignated b)).carrier.obj (whole k) := by
  rw [answer_eq]
  exact ⟨productChoice_satisfies k, productChoice_no_global_disjunct k⟩

/-- The map is recovered by the graph, although no single native function gives it. -/
theorem graph_not_native [Nontrivial k] :
    SheafGraph.assemble (chooseGraph k) = chooseMap k ∧
      ∀ f : PUnit.{u + 1} → ULift.{u} Bool,
        chooseGraph k ≠ SheafGraph.read (constantCarrierMap (productSpectrum k) f) := by
  refine ⟨SheafGraph.assemble_read _, ?_⟩
  intro f he
  have e : answer k = LocallyConstant.const (productSpectrum k) (f PUnit.unit) := by
    unfold answer
    rw [he, SheafGraph.value_read]
    rfl
  rw [answer_eq] at e
  apply productChoice_notConstant k (f PUnit.unit).down
  exact LocallyConstant.ext fun p => congrArg ULift.down (DFunLike.congr_fun e p)

/-- The locally split model category of Chapter 4 contains objects with no
global identification with any native structure. -/
theorem simultaneous_local_only [Nontrivial k] :
    ∃ T : Theory.{u}, ∃ A : ZariskiCopyingModels T (k × k),
      IsZariskiSplit T A.obj ∧ ¬ IsGloballySplit A.obj := by
  obtain ⟨A, ha⟩ := (productComponentModelCounterexamples k).1
  exact ⟨_, A, A.property.1, ha⟩

end

end SHIGURE.Reconstruction.SheafExamples
