import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Functor.Basic

/-! # Transport the original triangle and associativity laws through the refixes -/

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory

/-- Compare the triangle beginning with an identity after the same initial refix.
For the coefficient action of Construction 7.4, this is a cancellation lemma
for transport along the inclusion isomorphisms supplied by the fixed fiber. -/
theorem transportTower_leftUnit {C E : Type*} [Category* C] [Category* E]
    (G : C ⥤ E) {A B C₁ : C} {B' C' D' N' : E}
    (rId : A ⟶ B) (unit : B ⟶ C₁) (nUnit : A ⟶ C₁)
    (rB : G.obj B ⟶ B') (r : G.obj C₁ ⟶ C') (I : G.obj A ≅ B')
    (t : B' ⟶ D') (c : D' ⟶ C') (rComp : N' ⟶ D')
    (n : G.obj A ⟶ N') (c₀ : N' ⟶ G.obj C₁) (u : B' ⟶ C')
    (iterated : I.hom = G.map rId ≫ rB)
    (tSquare : I.hom ≫ t = n ≫ rComp) (cSquare : rComp ≫ c = c₀ ≫ r)
    (native : n ≫ c₀ = G.map nUnit) (unitSquare : rId ≫ unit = nUnit)
    (natural : G.map unit ≫ r = rB ≫ u) :
    t ≫ c = u := by
  apply (Iso.cancel_iso_hom_left I _ _).1
  calc
    _ = n ≫ c₀ ≫ r := by rw [← Category.assoc, tSquare, Category.assoc, cSquare]
    _ = G.map (rId ≫ unit) ≫ r := by rw [← Category.assoc, native, unitSquare]
    _ = _ := by rw [Functor.map_comp, Category.assoc, natural, iterated, Category.assoc]

/-- Compare the triangle ending with an identity after the same initial refix.
For the coefficient action of Construction 7.4, this is a cancellation lemma
for transport along the inclusion isomorphisms supplied by the fixed fiber. -/
theorem transportTower_rightUnit {C E : Type*} [Category* C] [Category* E]
    (G : C ⥤ E) {A B : C} {C' D' E' N' R' : E}
    (r : A ⟶ B) (rId : G.obj B ⟶ C') (I : G.obj A ≅ C')
    (t : C' ⟶ D') (c : D' ⟶ E') (rComp : N' ⟶ D') (rf : R' ⟶ E')
    (n : G.obj A ⟶ N') (c₀ : N' ⟶ R') (u : C' ⟶ E')
    (un : G.obj A ⟶ R') (un' : G.obj B ⟶ E')
    (iterated : I.hom = G.map r ≫ rId)
    (tSquare : I.hom ≫ t = n ≫ rComp) (cSquare : rComp ≫ c = c₀ ≫ rf)
    (native : n ≫ c₀ = un) (unitSquare : rId ≫ u = un')
    (natural : G.map r ≫ un' = un ≫ rf) :
    t ≫ c = u := by
  apply (Iso.cancel_iso_hom_left I _ _).1
  calc
    _ = n ≫ c₀ ≫ rf := by rw [← Category.assoc, tSquare, Category.assoc, cSquare]
    _ = un ≫ rf := by rw [← Category.assoc, native]
    _ = G.map r ≫ un' := natural.symm
    _ = _ := by rw [← unitSquare, iterated, Category.assoc]

/-- The fixed associativity path follows native associativity and the cast square.
For the coefficient action of Construction 7.4, this is a cancellation lemma
for transport along the inclusion isomorphisms supplied by the fixed fiber. -/
theorem transportTower_assoc {E : Type*} [Category* E]
    {A B L L' R R' M M' N N' : E} (I : A ≅ B)
    (tL : B ⟶ L) (uL : L ⟶ L') (tR : B ⟶ R) (uR : R ⟶ R')
    (nL : A ⟶ M) (mL : M ⟶ N) (nR : A ⟶ M') (mR : M' ⟶ N')
    (rL : N ⟶ L') (rR : N' ⟶ R') (cast : L' ⟶ R') (eq : N' = N)
    (left : I.hom ≫ tL ≫ uL = nL ≫ mL ≫ rL)
    (right : I.hom ≫ tR ≫ uR = nR ≫ mR ≫ rR)
    (castSquare : rL ≫ cast = eqToHom eq.symm ≫ rR)
    (native : nL ≫ mL = nR ≫ mR ≫ eqToHom eq) :
    tL ≫ uL ≫ cast = tR ≫ uR := by
  apply (Iso.cancel_iso_hom_left I _ _).1
  calc
    _ = (nL ≫ mL ≫ rL) ≫ cast := by
      rw [← Category.assoc tL, ← Category.assoc I.hom, left]
    _ = (nL ≫ mL) ≫ eqToHom eq.symm ≫ rR := by
      rw [Category.assoc nL, Category.assoc mL, castSquare, ← Category.assoc nL]
    _ = _ := by
      rw [native]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact right.symm

end SHIGURE.SemanticChanges.NativeFixedReduct
