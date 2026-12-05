import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialStructures
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisons

/-! # Arbitrary linear state maps between independent polynomial sheaf models

The state maps are actual module-sheaf morphisms. Their primitive conditions
use the original Part I translated graphs on every test scheme. The state
maps need not be invertible; invertibility belongs to endpoint comparisons.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory
open SHIGURE.SemanticChanges

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}

/-- All raw linear sheaf maps between the independently given endpoint carriers. -/
abbrev SheafPolynomialCarrierMaps (i : Interpretation S T)
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e) :=
  ∀ s, A.str.carrier s ⟶ B.str.carrier (i.onSort s)

/-- Read the original sheaf maps as carrier functions on each actual test scheme. -/
def SheafPolynomialCarrierMaps.eval {i : Interpretation S T}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (H : SheafPolynomialCarrierMaps i A B) (Y : Scheme.{u}) (g : Y ⟶ X) :
    CarrierMaps i (A.toModel Y g) (B.toModel Y g) :=
  fun s x => x ≫ (Scheme.Modules.pullback g).map (H s)

/-- Primitive graph equations are checked on every original test, separately from the raw maps. -/
def SheafPolynomialPreserves (i : Interpretation S T)
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialCarrierMaps i A B) : Prop :=
  ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
    PrimitivePreserves i (A.toModel Y g) (B.toModel Y g) (H.eval Y g)

/-- A polynomial change retains arbitrary linear state maps and the literal translated conditions. -/
structure SheafPolynomialChange (i : Interpretation S T)
    (A : SheafPolynomialModel X S m d) (B : SheafPolynomialModel X T n e) where
  /-- The actual sheaf maps at all variable and shared sorts. -/
  onSort : SheafPolynomialCarrierMaps i A B
  /-- The original translated primitive conditions, on all tests. -/
  preserves : SheafPolynomialPreserves i A B onSort

/-- Evaluation gives an original raw primitive change, retaining both independent endpoint models. -/
def SheafPolynomialChange.toPrimitiveChange {i : Interpretation S T}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (H : SheafPolynomialChange i A B) (Y : Scheme.{u}) (g : Y ⟶ X) : PrimitiveChange i :=
  ⟨A.toModel Y g, B.toModel Y g, ⟨H.onSort.eval Y g, H.preserves Y g⟩⟩

/-- The actual Part I model arrow has exactly the original pulled-back sheaf components. -/
@[simp] theorem SheafPolynomialChange.toModelHom_apply {i : Interpretation S T}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
    (H : SheafPolynomialChange i A B) (Y : Scheme.{u}) (g : Y ⟶ X)
    (s : S.signature.SortType) (x : ModulePoint (A.str.carrier s) g) :
    (H.toPrimitiveChange Y g).comparison.toModelHom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullback g).map (H.onSort s) := rfl

end SHIGURE.PolynomialRealizations
