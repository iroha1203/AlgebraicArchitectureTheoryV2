import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolFinite

/-! # The homogeneous solutions of a finite-stage protocol in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Exhaustion.Equations
open Exhaustion.Equations.Protocol SemanticChanges.AffineProtocol.FiniteFragment
namespace Prefix
variable (n : ℕ)

/-- The equation at every visible row of the actual kernel. -/
theorem twice (x : (matrix n).ker) (i : ℕ) (h : i < n) :
    x.val ⟨i,h.le⟩ = 2 * x.val ⟨i+1,h⟩ :=
  sub_eq_zero.mp (congrFun (AddMonoidHom.mem_ker.mp x.property)
    ⟨i,(visible ℤ i n).mpr h⟩)

/-- Restrict the kernel vector to finite ordinals for Example 7.11. -/
def homogeneous (x : (matrix n).ker) :
    Solutions n (fun _ => (0 : ℤ)) (fun _ => 0) :=
  ⟨fun i => x.val ⟨i.val,Nat.le_of_lt_succ i.isLt⟩,fun i =>
    (sub_eq_zero.mpr (twice n x i.val i.isLt)).trans (sub_zero _).symm⟩

/-- The homomorphism reading the last integer. -/
def last : (matrix n).ker →+ ℤ where
  toFun x := x.val ⟨n,Nat.le_refl n⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- This is an additive identification, naturality of the transitions
will use the last visible equation. -/
def coordinate : (matrix n).ker ≃+ ℤ := by
  apply AddEquiv.ofBijective (last n)
  constructor
  · intro x y h
    have e : homogeneous n x = homogeneous n y :=
      (terminalEquiv _ _ n).injective h
    apply Subtype.ext
    funext i
    exact congrArg (fun z => z.val (⟨i.val,Nat.lt_succ_of_le i.property⟩ : Fin (n+1))) e
  · exact fun t => ⟨⟨solve n 0 t,solve_eq n 0 t⟩,solve_last n 0 t⟩

end Prefix

end SHIGURE.Protocol
