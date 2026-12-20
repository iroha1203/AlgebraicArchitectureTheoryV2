import Formal.SHIGURE.Part6.OverwritePareto.Network.Laws

/-! # Recovering the entire primitive replacement from (21.20)

## Implementation notes

The physical output is an arbitrary family of functions satisfying
the given slope, the untouched operation constraints and the actual
face equalities. Its description contains no hidden replacement vector.
Reading each chosen edge at zero provides the explicit inverse.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Overwrite

/-- Physical replacements for a fixed input and designation. Test the
projected linear part by differences and check every face on all states. -/
def IsReplacement (v : P) (g : Edge V → A → A) : Prop :=
  (∀ e x, g e x - g e 0 = D.M e x) ∧
  (∀ e ∉ K, g e = D.edge v e) ∧
  ∀ f x, D.compare v f (run g (W.left f) x) = run g (W.right f) x

/-- Read a concrete assignment at each chosen edge without using the input. -/
def readValues (g : Edge V → A → A) (e : ↥K) : A := g e.val 0

/-- Reading the generated operations returns the same coefficient vector. -/
theorem read_overwrite (a : ↥K → A) (v : P) :
    readValues K (D.overwrite K a v) = a :=
  funext (D.overwrite_zero K a v)

/-- Any physical replacement is determined by the observed values on its
written edges, with the input-specific operations on the complement. -/
theorem overwrite_read {v : P} {g : Edge V → A → A} (h : D.IsReplacement K v g) :
    D.overwrite K (readValues K g) v = g := by
  funext e x
  by_cases he : e ∈ K
  · rw [D.overwrite_mem K _ v e he]
    exact (sub_eq_iff_eq_add.mp (h.1 e x)).symm
  · rw [D.overwrite_out K _ v e he, h.2.1 e he]

/-- The generated family always has the prescribed projection and is
untouched off the designation. Its remaining condition is exactly the laws. -/
theorem isReplacement_iff (a : ↥K → A) (v : P) :
    D.IsReplacement K v (D.overwrite K a v) ↔ D.Laws K a v :=
  ⟨fun h => h.2.2, fun h => ⟨D.overwrite_linear K a v,
    fun e he => funext (D.overwrite_out K a v e he), h⟩⟩

/-- Theorem 21.28. Recovery by evaluating at zero is inverse to realization
on every actual operation, including those outside the designated set. -/
def operationValues (v : P) :
    {g // D.IsReplacement K v g} ≃ {a // D.Laws K a v} where
  toFun g := ⟨readValues K g.val, (D.isReplacement_iff K _ v).mp
    (by rw [D.overwrite_read K g.property]; exact g.property)⟩
  invFun a := ⟨D.overwrite K a.val v, (D.isReplacement_iff K a.val v).mpr a.property⟩
  left_inv g := Subtype.ext (D.overwrite_read K g.property)
  right_inv a := Subtype.ext (D.read_overwrite K a.val v)

variable (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

/-- The full bijection of physical replacements with solutions of (21.20). -/
def operationEquiv (v : P) :
    {g // D.IsReplacement K v g} ≃
      {a // D.overwriteD K a = D.overwriteBase K + D.overwriteB K v} :=
  (D.operationValues K v).trans (D.valuesEquiv K align v)

/-- Read the concrete coefficient at zero as in the proof of Theorem 21.28. -/
theorem operationEquiv_apply (v : P) (g : {g // D.IsReplacement K v g}) (e : ↥K) :
    (D.operationEquiv K align v g).val e = g.val e.val 0 := rfl

/-- Each equation solution determines the whole physical action on states. -/
theorem operationEquiv_symm_apply (v : P)
    (a : {a // D.overwriteD K a = D.overwriteBase K + D.overwriteB K v}) :
    ((D.operationEquiv K align v).symm a).val = D.overwrite K a.val v := rfl

end SHIGURE.Ariadne.Network.Primitives
