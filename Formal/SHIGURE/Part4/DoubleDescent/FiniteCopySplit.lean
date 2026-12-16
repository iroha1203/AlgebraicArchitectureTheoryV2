import Formal.SHIGURE.Part4.DoubleDescent.SheafLawsModels
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitCharts
import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitNative

/-! # Local splitting with finite native carriers in Section 10.1

## Implementation notes

Record the finite carriers on the native models witnessing Chapter 4 splitting.
This does not assert finiteness of sections on arbitrary disconnected tests.
-/

noncomputable section
namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying

universe u
variable {S : Scheme.{u}} (T : Theory.{u})

/-- The splitting of Chapter 4 with the carrier bound of Section 10.1. -/
def split : ObjectProperty (SheafStructure T.signature (Scheme.zariskiTopology.over S)) :=
  fun A => ∃ C : Scheme.OpenCover.{u} S, ∀ i : C.I₀, ∃ M : Model T,
    (∀ s, Finite (M.obj.carrier s)) ∧
      Nonempty (restrictStructure (C.f i) A ≅ constantStructure (C.X i) M.obj)

/-- These are actual copying models, with every required Law. -/
theorem copying {A : SheafStructure T.signature (Scheme.zariskiTopology.over S)}
    (h : split T A) : zariskiCopyingProperty T S A := by
  obtain ⟨C, hC⟩ := h
  choose M _ e using hC
  refine ⟨⟨C, fun i => ⟨M i, e i⟩⟩, fun l => holdsLaw_of_openCover C A (T.law l) ?_⟩
  exact fun i => SheafStructure.holdsLaw_of_iso (e i).some.symm (T.law l)
    (constantStructure_holdsLaw _ _ ((M i).property l))

/-- A constant finite model supplies its own local witnesses. -/
theorem constant (S : Scheme.{u}) (M : Model T) (h : ∀ s, Finite (M.obj.carrier s)) :
    split T (constantStructure S M.obj) :=
  ⟨S.affineCover, fun i => ⟨M, h, ⟨eqToIso (restrictConstantStructure (S.affineCover.f i) M.obj)⟩⟩⟩

/-- A point detects finiteness of the original labels in every constant copy. -/
theorem finite_at (x : S) (M : Model T) (h : split T (constantStructure S M.obj))
    (s : T.signature.SortType) : Finite (M.obj.carrier s) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨y, _⟩ := C.covers x
  obtain ⟨N, hN, ⟨e⟩⟩ := hC (C.idx x)
  let f : constantCarrier (C.X (C.idx x)) (M.obj.carrier s) ≅
      constantCarrier (C.X (C.idx x)) (N.obj.carrier s) :=
    ⟨e.hom.onSort s, e.inv.onSort s,
      congrFun (congrArg SheafStructure.Hom.onSort e.hom_inv_id) s,
      congrFun (congrArg SheafStructure.Hom.onSort e.inv_hom_id) s⟩
  letI := hN s
  exact Finite.of_equiv _ (ConstSplit.readIso f y).symm

end SHIGURE.FiniteCopy
