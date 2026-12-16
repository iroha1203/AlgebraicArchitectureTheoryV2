import Formal.SHIGURE.Part4.DoubleDescent.FiniteCopyFrames

/-! # A common open cover for the change of frame on every shared sort -/

noncomputable section
namespace SHIGURE.FiniteCopy
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} {S : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- On each chart of one Zariski cover, every transition table agrees with
its value at the same point, as required by `CopyGlue.recover`. -/
theorem fixed_cover [Finite U.Retained] [Finite K.Index] (D : CopyGlue.Frames K A)
    (fin : ∀ i (s : SortName (K.piece i)), Finite ((D.model i).obj.carrier s.val)) :
    ∃ C : Scheme.OpenCover.{u} S, ∀ k : C.I₀, ∃ x : S, ∀ i j s hi hj (t : C.X k),
      ConstSplit.read (CopyGlue.table D i j s hi hj) (C.f k t) =
        ConstSplit.read (CopyGlue.table D i j s hi hj) x := by
  let shared := fun p : K.Index × K.Index => SortName (inter (K.piece p.1) (K.piece p.2))
  haveI : ∀ p, Finite (shared p) := by
    intro p
    exact Finite.of_injective
      (fun s : shared p => (⟨Declaration.sort s.val, K.subset p.1 s.property.1⟩ : U.Retained))
      (fun _ _ h => Subtype.ext (Declaration.sort.inj (congrArg Subtype.val h)))
  let I := Σ p, shared p
  let X := fun a : I => (D.model a.1.2).obj.carrier a.2.val
  let Y := fun a : I => (D.model a.1.1).obj.carrier a.2.val
  haveI : ∀ a, Finite (X a) := fun a => fin a.1.2 ⟨a.2.val, a.2.property.2⟩
  let f : ∀ a, constantCarrier S (X a) ⟶ constantCarrier S (Y a) :=
    fun a => CopyGlue.table D a.1.1 a.1.2 a.2.val a.2.property.1 a.2.property.2
  refine ⟨ConstSplit.tableCover (D := X) (E := Y) f, fun k => ⟨k, ?_⟩⟩
  intro i j s hi hj t
  exact ConstSplit.read_eq (D := X) (E := Y) f k t ⟨(i, j), ⟨s, hi, hj⟩⟩

end SHIGURE.FiniteCopy
