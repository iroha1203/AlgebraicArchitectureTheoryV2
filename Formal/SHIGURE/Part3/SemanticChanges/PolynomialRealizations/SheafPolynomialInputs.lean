import Formal.SHIGURE.Part1.Signature
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ModuleSheafNaturalMaps
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Actual finite inputs of sheaf polynomial operations

The input is the finite direct sum over variable positions, including repeated
sorts. Its points form the cartesian product of the individual module points.
The empty context therefore has one assignment and a zero input module.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent

/-- Every typed position lies strictly below the length of its original context. -/
private theorem position_lt {S : Type u} {Γ : List S} {s : S} (v : Var Γ s) :
    v.position < Γ.length := by
  induction v with
  | here => exact Nat.zero_lt_succ _
  | there v ih => exact Nat.succ_lt_succ ih

/-- The positions of an ordered context are finite even if the set of sorts is infinite. -/
instance contextPositionsFinite {S : Type u} (Γ : List S) : Finite (Σ s, Var Γ s) :=
  Finite.of_injective
    (fun v : (Σ s, Var Γ s) => (⟨v.2.position, position_lt v.2⟩ : Fin Γ.length))
    (fun _ _ h => Var.position_injective Γ (congrArg Fin.val h))

/-- Choose the finite enumeration needed for finite rank sums on context positions. -/
instance contextPositionsFintype {S : Type u} (Γ : List S) : Fintype (Σ s, Var Γ s) :=
  Fintype.ofFinite _

variable {X : Scheme.{u}} {S : Type u}

/-- The actual finite direct sum of all argument sheaves, retaining each repeated position. -/
abbrev polynomialInputModule (E : S → X.Modules) (Γ : List S) : X.Modules :=
  ∐ (fun v : (Σ s, Var Γ s) => E v.1)

/-- Pulling back the finite direct sum gives the product of the pulled-back argument sheaves. -/
def polynomialInputPullbackProductIso (E : S → X.Modules) (Γ : List S)
    {T : Scheme.{u}} (g : T ⟶ X) :
    (Scheme.Modules.pullback g).obj (polynomialInputModule E Γ) ≅
      ∏ᶜ (fun v : (Σ s, Var Γ s) => (Scheme.Modules.pullback g).obj (E v.1)) := by
  letI : HasBiproduct (fun v : (Σ s, Var Γ s) =>
      (Scheme.Modules.pullback g).obj (E v.1)) := HasBiproduct.of_hasCoproduct _
  exact PreservesCoproduct.iso (Scheme.Modules.pullback g) (fun v : (Σ s, Var Γ s) => E v.1) ≪≫
    (biproductIso (fun v : (Σ s, Var Γ s) =>
      (Scheme.Modules.pullback g).obj (E v.1))).symm

/-- Points of the true finite input are exactly native typed assignments on every test scheme. -/
def polynomialInputPointEquiv (E : S → X.Modules) (Γ : List S)
    {T : Scheme.{u}} (g : T ⟶ X) :
    ModulePoint (polynomialInputModule E Γ) g ≃
      Assignment (fun s => ModulePoint (E s) g) Γ where
  toFun x := ⟨fun {s} v => x ≫ (polynomialInputPullbackProductIso E Γ g).hom ≫
    Pi.π (fun v : (Σ s, Var Γ s) => (Scheme.Modules.pullback g).obj (E v.1)) ⟨s, v⟩⟩
  invFun a := Pi.lift (fun v : (Σ s, Var Γ s) => a.get v.2) ≫
    (polynomialInputPullbackProductIso E Γ g).inv
  left_inv x := by
    apply (cancel_mono (polynomialInputPullbackProductIso E Γ g).hom).mp
    apply Pi.hom_ext
    intro v
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_π]
  right_inv a := by
    apply Assignment.ext
    intro s v
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_π]

end SHIGURE.PolynomialRealizations
