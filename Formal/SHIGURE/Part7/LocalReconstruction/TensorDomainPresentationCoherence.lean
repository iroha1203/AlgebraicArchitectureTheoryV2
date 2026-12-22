import Formal.SHIGURE.Part7.LocalReconstruction.PresentationCoherence
import Formal.SHIGURE.Part7.LocalReconstruction.ReadingCoherence

/-! # Comparison maps for the generator presentation of Theorem 22.2a(1)

## Implementation notes

A comparison with the tensor construction is available at each coefficient
map. Conjugating the tensor comparisons defines actual maps between two
iterated quotients and a single quotient. We keep all six change functors
visible in the associativity statement, so it also applies to restricted
categories of models. The last two lemmas identify these constructions on
tables with transport of the corresponding maps of native diagrams.
-/

noncomputable section

namespace SHIGURE.Reconstruction.PresentationCoherence

open CategoryTheory

section Diagrams

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {F F' : A ⥤ B} {G G' : B ⥤ C} {H H' : C ⥤ D}
  {P P' : A ⥤ C} {Q Q' : B ⥤ D} {T T' : A ⥤ D}

/-- Identify the quotient at the identity map with the original table. -/
def inducedUnit {I I' : A ⥤ A} (i : I' ≅ I) (u : I ≅ 𝟭 A) : I' ≅ 𝟭 A :=
  i ≪≫ u

/-- The comparison to the tensor construction intertwines the units. -/
theorem inducedUnit_square {I I' : A ⥤ A} (i : I' ≅ I) (u : I ≅ 𝟭 A) :
    inducedUnit i u = i ≪≫ u := rfl

/-- Compare two successive quotient constructions with the direct one. -/
def inducedTower (f : F' ≅ F) (g : G' ≅ G) (p : P' ≅ P) (α : F ⋙ G ≅ P) :
    F' ⋙ G' ≅ P' :=
  Functor.isoWhiskerRight f G' ≪≫ Functor.isoWhiskerLeft F g ≪≫ α ≪≫ p.symm

/-- Both routes to the direct tensor product coincide as natural isomorphisms. -/
theorem inducedTower_square (f : F' ≅ F) (g : G' ≅ G) (p : P' ≅ P) (α : F ⋙ G ≅ P) :
    inducedTower f g p α ≪≫ p =
      Functor.isoWhiskerRight f G' ≪≫ Functor.isoWhiskerLeft F g ≪≫ α := by
  apply Iso.ext
  simp only [inducedTower, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- An initial identity acts by the quotient functor applied to the unit. -/
theorem induced_first {I I' : A ⥤ A} (i : I' ≅ I) (f : F' ≅ F) (u : I ≅ 𝟭 A)
    (α : I ⋙ F ≅ F)
    (h : α.hom = Functor.whiskerRight u.hom F ≫ (Functor.leftUnitor F).hom) :
    (inducedTower i f f α).hom =
      Functor.whiskerRight (inducedUnit i u).hom F' ≫ (Functor.leftUnitor F').hom := by
  apply NatTrans.ext
  funext X
  simpa [inducedUnit_square] using
    unit_first i f u (inducedTower_square i f f α)
      (fun Y => by simpa using NatTrans.congr_app h Y) X

/-- A final identity acts by the quotient unit on the changed object. -/
theorem induced_second {I I' : B ⥤ B} (f : F' ≅ F) (i : I' ≅ I) (u : I ≅ 𝟭 B)
    (α : F ⋙ I ≅ F)
    (h : α.hom = Functor.whiskerLeft F u.hom ≫ (Functor.rightUnitor F).hom) :
    (inducedTower f i f α).hom =
      Functor.whiskerLeft F' (inducedUnit i u).hom ≫ (Functor.rightUnitor F').hom := by
  apply NatTrans.ext
  funext X
  simpa using
    unit_second f i u (inducedTower_square f i f α)
      (fun Y => by simpa using NatTrans.congr_app h Y) X

/-- Both ways to eliminate two intermediate quotient presentations agree. -/
theorem induced_three (f : F' ≅ F) (g : G' ≅ G) (h : H' ≅ H)
    (p : P' ≅ P) (q : Q' ≅ Q) (t : T' ≅ T)
    (α : F ⋙ G ≅ P) (β : P ⋙ H ≅ T) (γ : G ⋙ H ≅ Q) (δ : F ⋙ Q ≅ T)
    (e : Functor.whiskerRight α.hom H ≫ β.hom =
      (Functor.associator F G H).hom ≫ Functor.whiskerLeft F γ.hom ≫ δ.hom) :
    Functor.whiskerRight (inducedTower f g p α).hom H' ≫ (inducedTower p h t β).hom =
      (Functor.associator F' G' H').hom ≫
        Functor.whiskerLeft F' (inducedTower g h q γ).hom ≫ (inducedTower f q t δ).hom := by
  apply NatTrans.ext
  funext X
  simpa using
    tower_three f g h p q t (inducedTower_square f g p α) (inducedTower_square p h t β)
      (inducedTower_square g h q γ) (inducedTower_square f q t δ)
      (fun Y => by simpa using NatTrans.congr_app e Y) X

end Diagrams

universe u v

open ReadingTransport

variable {A B C L M N : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  [Category.{v} L] [Category.{v} M] [Category.{v} N]
  (e : Cat.of A ≅ Cat.of L) (d : Cat.of B ≅ Cat.of M) (b : Cat.of C ≅ Cat.of N)

/-- Reading or assembling the induced unit uses the same comparison
as first transporting the native unit to tables. -/
theorem unit_induced {I I' : A ⥤ A} (i : I' ≅ I) (u : I ≅ 𝟭 A) :
    unit e (inducedUnit i u) = inducedUnit (cell e e i) (unit e u) := by
  rw [inducedUnit_square, inducedUnit_square, unit_compare, unit_compare,
    ← compare_rfl e e i, compare_trans]

/-- Formation of the quotient tower commutes with the actual isomorphisms
of categories implementing reading and assembly. -/
theorem composition_induced {F F' : A ⥤ B} {G G' : B ⥤ C} {P P' : A ⥤ C}
    (f : F' ≅ F) (g : G' ≅ G) (p : P' ≅ P) (α : F ⋙ G ≅ P) :
    composition e d b (inducedTower f g p α) =
      inducedTower (cell e d f) (cell d b g) (cell e b p) (composition e d b α) := by
  apply Iso.ext
  apply (cancel_mono (cell e b p).hom).mp
  change (_ ≪≫ cell e b p).hom = (_ ≪≫ cell e b p).hom
  rw [inducedTower_square, composition_compare, composition_compare,
    ← compare_rfl e d f, ← compare_rfl d b g, ← compare_rfl e b p,
    compare_trans, inducedTower_square, compare_right, compare_left, compare_trans, compare_trans]

end SHIGURE.Reconstruction.PresentationCoherence
