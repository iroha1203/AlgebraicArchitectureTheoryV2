import Formal.SHIGURE.Part4.Ariadne.PieceLocality

/-! # Restriction between closed parts in Construction 11.2

## Implementation notes

Each inclusion acts on the four products by retaining the original
coordinates. Surjectivity holds degree by degree. For compatibility
with the differentials, lift a local cochain to the whole presentation
and use locality on both parts via `Piece.localMap_res`.
-/

noncomputable section
namespace SHIGURE.Ariadne.Closed.Sub
open CategoryTheory Quiver
universe u v w t i j m n
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells V} {U W Z : Closed K} (h : U.Sub W) (R : Selection p q X)

/-- Retain vertex values, including those at isolated vertices. -/
abbrev res0 : W.C0 R →+ U.C0 R := Piece.res R.A h.1

/-- Keep the correction for each retained edge name. -/
abbrev res1 : W.C1 R →+ U.C1 R := Piece.res (fun e : Edge V => R.A e.2.1) h.2.1

/-- Restrict face values in the original target groups. -/
abbrev res2 : W.C2 R →+ U.C2 R := Piece.res (fun f : K.F => R.A (K.tgt f)) h.2.2.1

/-- Restrict values on three-cells at their common path endpoints. -/
abbrev res3 : W.C3 R →+ U.C3 R := Piece.res (fun g : K.G => R.A (K.finish g)) h.2.2.2

/-- A vertex assignment lifts by zero on the extra vertices. -/
theorem res0_surjective : Function.Surjective (h.res0 R) :=
  Piece.res_surjective R.A h.1

/-- An edge correction extends by zero on the other edge names. -/
theorem res1_surjective : Function.Surjective (h.res1 R) :=
  Piece.res_surjective (fun e : Edge V => R.A e.2.1) h.2.1

/-- Every face cochain lifts, without imposing a cocycle condition. -/
theorem res2_surjective : Function.Surjective (h.res2 R) :=
  Piece.res_surjective (fun f : K.F => R.A (K.tgt f)) h.2.2.1

/-- Extending by zero lifts any three-cell assignment. -/
theorem res3_surjective : Function.Surjective (h.res3 R) :=
  Piece.res_surjective (fun g : K.G => R.A (K.finish g)) h.2.2.2

/-- Vertex restriction through an intermediate part preserves each value. -/
theorem res0_trans (k : W.Sub Z) (b : Z.C0 R) :
    h.res0 R (k.res0 R b) = (h.trans k).res0 R b := rfl

/-- Intermediate restriction preserves the names of parallel edges. -/
theorem res1_trans (k : W.Sub Z) (a : Z.C1 R) :
    h.res1 R (k.res1 R a) = (h.trans k).res1 R a := rfl

/-- Face coordinates agree along either route through nested parts. -/
theorem res2_trans (k : W.Sub Z) (c : Z.C2 R) :
    h.res2 R (k.res2 R c) = (h.trans k).res2 R c := rfl

/-- The two routes to the smallest part retain the same three-cells. -/
theorem res3_trans (k : W.Sub Z) (d : Z.C3 R) :
    h.res3 R (k.res3 R d) = (h.trans k).res3 R d := rfl

/-- Compute the vertex restriction of a global cochain in two stages. -/
theorem res0_cut (b : R.C0) : h.res0 R (W.cut0 R b) = U.cut0 R b := rfl

/-- A global correction gives the same local edges through any larger part. -/
theorem res1_cut (a : R.C1) : h.res1 R (W.cut1 R a) = U.cut1 R a := rfl

/-- Global face data restrict consistently on overlaps. -/
theorem res2_cut (c : R.C2 K) : h.res2 R (W.cut2 R c) = U.cut2 R c := rfl

/-- Global three-cell data restrict consistently on overlaps. -/
theorem res3_cut (d : R.C3 K) : h.res3 R (W.cut3 R d) = U.cut3 R d := rfl

/-- Both endpoints of a retained edge lie in the smaller part,
so the vertex differential commutes with restriction. -/
theorem d0_res (b : W.C0 R) :
    U.d0 R (h.res0 R b) = h.res1 R (W.d0 R b) :=
  Piece.localMap_res R.d0 h.1 h.2.1 (U.d0_cut R) (W.d0_cut R) b

/-- Both paths of each retained face use only retained corrections. -/
theorem d1_res (a : W.C1 R) :
    U.d1 R (h.res1 R a) = h.res2 R (W.d1 R a) :=
  Piece.localMap_res (R.d1 K) h.2.1 h.2.2.1 (U.d1_cut R) (W.d1_cut R) a

/-- The two rewrite sums of each retained three-cell use only retained faces. -/
theorem d2_res (c : W.C2 R) :
    U.d2 R (h.res2 R c) = h.res3 R (W.d2 R c) :=
  Piece.localMap_res (R.d2 K) h.2.2.1 h.2.2.2 (U.d2_cut R) (W.d2_cut R) c

end SHIGURE.Ariadne.Closed.Sub
