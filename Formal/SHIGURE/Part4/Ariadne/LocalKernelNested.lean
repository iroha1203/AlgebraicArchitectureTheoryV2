import Formal.SHIGURE.Part4.Ariadne.LocalKernelData

/-! # Restrictions of relative cochains in Theorem 11.6

## Implementation notes

The two maps to the overlap in (11.6) come from inclusions of closed
pieces. Using `Piece.restrict` keeps the vanishing condition on the
intersection with `P` and avoids choosing extensions. On underlying
cochains the maps are the restrictions of Construction 11.2, so their
compatibility with the differentials follows by subtype extensionality.
-/

noncomputable section
namespace SHIGURE.Ariadne.LocalKernel
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {U W Z : Closed K}
  (P : Closed K) (R : Selection p q X) (h : U.Sub W)

/-- Restriction in (11.6) for reidentifications on the shared vertices. -/
abbrev res0 : C0 P W R →+ C0 P U R :=
  Piece.restrict R.A P.vertices h.1

/-- Restriction in (11.6) for corrections on the shared edges. -/
abbrev res1 : C1 P W R →+ C1 P U R :=
  Piece.restrict (fun e : Edge V => R.A e.2.1) P.edges h.2.1

/-- Restriction in (11.6) for defects on the shared faces. -/
abbrev res2 : C2 P W R →+ C2 P U R :=
  Piece.restrict (fun f : K.F => R.A (K.tgt f)) P.faces h.2.2.1

/-- Restriction in (11.6) for relations on the shared three-cells. -/
abbrev res3 : C3 P W R →+ C3 P U R :=
  Piece.restrict (fun g : K.G => R.A (K.finish g)) P.triples h.2.2.2

/-- In (11.6), `res0` takes global vertex data on a piece to their direct restriction. -/
theorem res0_cut (a : P.rel0 R) :
    res0 P R h (cut0 P W R a) = cut0 P U R a :=
  Piece.restrict_project R.A P.vertices h.1 a

/-- In (11.6), `res1` takes global edge data on a piece to their direct restriction. -/
theorem res1_cut (a : P.rel1 R) :
    res1 P R h (cut1 P W R a) = cut1 P U R a :=
  Piece.restrict_project (fun e : Edge V => R.A e.2.1) P.edges h.2.1 a

/-- In (11.6), `res2` takes global face data on a piece to their direct restriction. -/
theorem res2_cut (a : P.rel2 R) :
    res2 P R h (cut2 P W R a) = cut2 P U R a :=
  Piece.restrict_project (fun f : K.F => R.A (K.tgt f)) P.faces h.2.2.1 a

/-- In (11.6), `res3` takes global three-cell data on a piece to their direct restriction. -/
theorem res3_cut (a : P.rel3 R) :
    res3 P R h (cut3 P W R a) = cut3 P U R a :=
  Piece.restrict_project (fun g : K.G => R.A (K.finish g)) P.triples h.2.2.2 a

/-- The vertex map `res0` in (11.6) composes along nested closed pieces. -/
theorem res0_trans (k : W.Sub Z) (a : C0 P Z R) :
    res0 P R h (res0 P R k a) = res0 P R (h.trans k) a :=
  Piece.restrict_trans R.A P.vertices h.1 k.1 a

/-- The edge map `res1` in (11.6) composes along nested closed pieces. -/
theorem res1_trans (k : W.Sub Z) (a : C1 P Z R) :
    res1 P R h (res1 P R k a) = res1 P R (h.trans k) a :=
  Piece.restrict_trans (fun e : Edge V => R.A e.2.1) P.edges h.2.1 k.2.1 a

/-- The face map `res2` in (11.6) composes along nested closed pieces. -/
theorem res2_trans (k : W.Sub Z) (a : C2 P Z R) :
    res2 P R h (res2 P R k a) = res2 P R (h.trans k) a :=
  Piece.restrict_trans (fun f : K.F => R.A (K.tgt f)) P.faces h.2.2.1 k.2.2.1 a

/-- The three-cell map `res3` in (11.6) composes along nested closed pieces. -/
theorem res3_trans (k : W.Sub Z) (a : C3 P Z R) :
    res3 P R h (res3 P R k a) = res3 P R (h.trans k) a :=
  Piece.restrict_trans (fun g : K.G => R.A (K.finish g)) P.triples h.2.2.2 k.2.2.2 a

/-- The `d0` square in (11.6) commutes because closed pieces contain
the endpoints of every retained edge. -/
theorem d0_res (a : C0 P W R) :
    d0 P U R (res0 P R h a) = res1 P R h (d0 P W R a) :=
  Subtype.ext (h.d0_res R a.val)

/-- The `d1` square in (11.6) commutes because closed pieces contain
both paths of each retained face. -/
theorem d1_res (a : C1 P W R) :
    d1 P U R (res1 P R h a) = res2 P R h (d1 P W R a) :=
  Subtype.ext (h.d1_res R a.val)

/-- The `d2` square in (11.6) commutes because closed pieces contain
both rewrite sequences of each retained three-cell. -/
theorem d2_res (a : C2 P W R) :
    d2 P U R (res2 P R h a) = res3 P R h (d2 P W R a) :=
  Subtype.ext (h.d2_res R a.val)

end SHIGURE.Ariadne.LocalKernel
