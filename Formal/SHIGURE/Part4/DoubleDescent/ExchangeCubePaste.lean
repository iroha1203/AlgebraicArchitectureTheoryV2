import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeData

/-! # Pasting the comparison squares in Theorem 10.6

## Implementation notes

The two orders of restriction identify the endpoints of a map by
isomorphisms. Strict equality of endpoints would lose those comparisons.
Use `isoMk` to compose the endpoint squares in the category of transitions.
Only the reverse implication needs faithfulness on overlaps.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {E : Type a} [Category.{b} E] {H : Type c} [Category.{d} H]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {E' : Type a'} [Category.{b'} E'] {H' : Type c'} [Category.{d'} H']
  {F : C ⥤ C'} {G : D ⥤ D'} {J : E ⥤ E'} {R : H ⥤ H'}
  (K : Grid C D E H) (N : Grid C' D' E' H')
  {p q : C ⥤ D} {p' q' : C' ⥤ D'}

/-- Test a square after identifying both ends of a transported map.
For the induction in Theorem 10.6 the identifications come from the
exchange comparisons and overlap faithfulness comes from Theorem 10.3. -/
theorem Change.paste_iff (L : Change p q p' q' F G) [G.Faithful]
    (X Y : Data p q) (X' Y' : Data p' q')
    (i : X'.obj ≅ F.obj X.obj) (j : Y'.obj ≅ F.obj Y.obj)
    (hi : p'.map i.hom ≫ (L.move X).iso.hom = X'.iso.hom ≫ q'.map i.hom)
    (hj : p'.map j.hom ≫ (L.move Y).iso.hom = Y'.iso.hom ≫ q'.map j.hom)
    (f : X.obj ⟶ Y.obj) :
    p.map f ≫ Y.iso.hom = X.iso.hom ≫ q.map f ↔
      p'.map (i.hom ≫ F.map f ≫ j.inv) ≫ Y'.iso.hom =
        X'.iso.hom ≫ q'.map (i.hom ≫ F.map f ≫ j.inv) := by
  let e := isoMk (A := X') (B := L.move X) i hi
  let d := isoMk (A := Y') (B := L.move Y) j hj
  constructor
  · intro h
    let g : X ⟶ Y := ⟨f, h⟩
    exact (e.hom ≫ L.apply.map g ≫ d.inv).comm
  · intro h
    let g : X' ⟶ Y' := ⟨i.hom ≫ F.map f ≫ j.inv, h⟩
    let r : L.move X ⟶ L.move Y := e.inv ≫ g ≫ d.hom
    have hr : r.app = F.map f := by
      change i.inv ≫ (i.hom ≫ F.map f ≫ j.inv) ≫ j.hom = F.map f
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply G.map_injective
    apply (L.square (A := X) (B := Y) f).mp
    rw [← hr]
    exact r.comm

end SHIGURE.Transition
