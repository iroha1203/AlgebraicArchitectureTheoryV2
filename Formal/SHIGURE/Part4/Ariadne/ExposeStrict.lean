import Formal.SHIGURE.Part4.Ariadne.StrictPairEquivalence

/-! # Strictly invertible comparisons in Theorem 11.9

## Implementation notes

A strict inverse recovers both readings on the other side.
Use equality isomorphisms for the unit and counit. Their shared
images are then identity transports by functoriality alone.
-/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open CategoryTheory StrictPair
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B}
  (F : I ⥤ I') (G : I' ⥤ I) (h : F ⋙ G = 𝟭 _) (h' : G ⋙ F = 𝟭 _) (hf : F ⋙ β' = β)

include hf h' in
/-- Shared projection equality for the inverse functor. -/
theorem inverse_shared : G ⋙ β = β' := by
  rw [← hf, ← Functor.assoc, h', Functor.id_comp]

variable {E : Type i} {A : E → Type j}
  (z : ∀ d, I → A d) (z' : ∀ d, I' → A d)
  (fz : ∀ d x, z' d (F.obj x) = z d x)

include fz h' in
/-- Matching of candidate readings for the inverse functor. -/
theorem inverse_values (d : E) (y : I') :
    z d (G.obj y) = z' d y :=
  (fz d (G.obj y)).symm.trans (congrArg (z' d) (Functor.congr_obj h' y))

/-- Theorem 11.9. It suffices to verify readings in one direction
for a pair of strictly inverse functors. -/
def external [∀ d, Zero (A d)] {D : Type l} {V : D → Type m} [∀ d, Zero (V d)]
    (γ : J ⥤ B) (v : ∀ d, J → V d) (S : Set E) (T : Set D) :
    Pair β γ (allowed z S) (allowed v T) ≌ Pair β' γ (allowed z' S) (allowed v T) :=
  StrictPair.equivalence F G hf (inverse_shared F G h' hf)
    (eqToIso h.symm) (eqToIso h')
    (fun x => by simp only [eqToIso.hom, eqToHom_app, eqToHom_map])
    (fun x => by simp only [eqToIso.hom, eqToHom_app, eqToHom_map])
    z z' fz (inverse_values F G h' z z' fz) γ v S T

end SHIGURE.Ariadne.Expose
