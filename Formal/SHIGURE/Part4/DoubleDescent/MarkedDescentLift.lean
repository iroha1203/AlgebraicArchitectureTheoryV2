import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentData

/-! # Lifting a chosen reconstruction to the endpoint fiber in Theorem 10.8

## Implementation notes

The comparison in Theorem 10.6 uses the specified local identification of
each reconstructed record. Choosing a fresh preimage in the endpoint fiber
could change that identification. Instead, `endpointFiberHom` retains the
given arrow and `asIso` uses invertibility in the groupoid of Construction 8.8.
-/

noncomputable section
namespace SHIGURE.MarkedDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {F : C ⥤ M} {G : D ⥤ N} {R : C ⥤ D} {S : M ⥤ N}
  (e : R ⋙ G ≅ F ⋙ S) {a : M} {b : N} (δ : S.obj a ≅ b)
  [S.Full] [S.Faithful]

/-- Object descent in Theorem 10.8. Full faithfulness on endpoints lifts
the transported mark and its inverse to the chosen global record. -/
def recover (X : EndpointFiber G b) (L : Lift R X.fst) : Lift (restrict e δ) X where
  obj := endpointFiberObj F a L.obj (mark e δ X L)
  localIso := by
    refine asIso (endpointFiberHom G b
      (x := (restrict e δ).obj (endpointFiberObj F a L.obj (mark e δ X L)))
      (y := X) L.localIso.hom ?_)
    change G.map L.localIso.hom ≫ X.iso.hom =
      e.hom.app L.obj ≫ S.map (mark e δ X L).hom ≫ δ.hom
    rw [mark_formula, onRestriction_hom]
    simp

/-- The object projection of `recover` exposes the descended identification
for the fixed endpoint in Theorem 10.8. -/
theorem recover_obj (X : EndpointFiber G b) (L : Lift R X.fst) :
    (recover e δ X L).obj = endpointFiberObj F a L.obj (mark e δ X L) := rfl

/-- Forgetting the mark in the local comparison of `recover` returns the
original comparison used in Theorem 10.6. -/
theorem recover_localIso_hom_fst (X : EndpointFiber G b) (L : Lift R X.fst) :
    (recover e δ X L).localIso.hom.fst = L.localIso.hom := rfl

end SHIGURE.MarkedDescent
