import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclField
import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsTransition
import Formal.SHIGURE.Part2.Schemes.ConstantRank

/-! # Prescribed ranks for the polynomial carriers of Setting 10.1

## Implementation notes

All sorts use the same carrier category, so the rank belongs to each sort
declaration. A single lift places the proposition in the universe of polynomial
operations and exposes the proof directly. Choosing local frames here would
add data that Setting 10.1 forgets when descending a based chart.
-/

noncomputable section
namespace SHIGURE.PolyDecl
open AlgebraicGeometry CategoryTheory SchemeDescent DeclFields

universe u

/-- The value of a sort declaration records the affine rank condition of Definition 6.1. -/
structure RankValue {S : Scheme.{u}} (M : S.Modules) (n : ℕ) : Type (u + 1) where
  /-- Recover the prescribed rank for use with the module descent API. -/
  down : IsFiniteLocallyFreeOfRank M n

variable (S : Scheme.{u}) {P : PrimitivePresentation.{u}} (s : P.signature.SortType) (n : ℕ)

/-- In Setting 10.1 the prescribed rank constrains the carrier alone.
Every linear map between two such carriers is allowed at this declaration. -/
def rank : DeclFields.Field.{u,u+1,u,u+1} (Bundle S) (.sort (P := P) s) where
  Value X := RankValue (X s (retained (P := P) s)).obj n
  Pres _ _ _ := True
  identity _ := trivial
  compose _ _ := trivial

/-- The sort field is inhabited exactly at the prescribed rank, including rank zero. -/
theorem nonempty_rank_iff (X : Family (Bundle S) (scope (P := P) (.sort s))) :
    Nonempty ((rank S (P := P) s n).Value X) ↔
      IsFiniteLocallyFreeOfRank (X s (retained (P := P) s)).obj n :=
  ⟨fun ⟨x⟩ => x.down, fun h => ⟨⟨h⟩⟩⟩

/-- Two rank values on the same carrier agree by proof irrelevance. -/
instance rankValueSubsingleton (X : Family (Bundle S) (scope (P := P) (.sort s))) :
    Subsingleton ((rank S (P := P) s n).Value X) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

/-- Transport the prescribed rank along the sort isomorphism in Theorem 10.3. -/
def rankChange : Change (rank S (P := P) s n) where
  move e x := ⟨x.down.ofIso ((ObjectProperty.ι
    (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule)).mapIso
      (e s (retained (P := P) s)))⟩
  forward _ _ := trivial
  backward _ _ := trivial

end SHIGURE.PolyDecl
