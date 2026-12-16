import Formal.SHIGURE.Part4.Ariadne.PieceCoordinates

/-! # Local computation of a cochain differential in Construction 11.2

## Implementation notes

Restriction of the result after zero extension defines a local map
for any additive operation. The commutative square requires a proof
that changing the discarded entries leaves the retained outputs fixed.
-/

noncomputable section
namespace SHIGURE.Ariadne.Piece
universe u v w t
variable {I : Type u} {J : Type w} {A : I → Type v} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
  (d : (∀ i, A i) →+ (∀ j, B j)) {U W : Set I} {S T : Set J}

/-- Local formula using a chosen zero extension. -/
def localMap (U : Set I) (S : Set J) : Values A U →+ Values B S :=
  (cut B S).comp (d.comp (extend A U))

/-- Independence from all discarded coordinates implies the restriction square. -/
theorem localMap_cut
    (h : ∀ a b, cut A U a = cut A U b → cut B S (d a) = cut B S (d b))
    (a : ∀ i, A i) : localMap d U S (cut A U a) = cut B S (d a) :=
  h (extend A U (cut A U a)) a (cut_extend A _)

/-- The square for nested pieces follows from the two squares for
global cochains and surjectivity of restriction. -/
theorem localMap_res (e : U ⊆ W) (f : S ⊆ T)
    (h : ∀ a, localMap d U S (cut A U a) = cut B S (d a))
    (k : ∀ a, localMap d W T (cut A W a) = cut B T (d a))
    (a : Values A W) :
    localMap d U S (res A e a) = res B f (localMap d W T a) := by
  obtain ⟨a, rfl⟩ := cut_surjective A W a
  rw [res_cut, h, k, res_cut]

/-- Two restricted global cochains agree exactly on retained entries. -/
theorem cut_eq {a b : ∀ i, A i} : cut A U a = cut A U b ↔ ∀ i ∈ U, a i = b i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i.val i.property⟩

end SHIGURE.Ariadne.Piece
