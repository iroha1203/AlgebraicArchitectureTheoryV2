import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-! # Comparing two supported restrictions of a refixed family

The context functors compose strictly. Their equality therefore supplies
the comparison both before and after the refix. The refix itself need
not be an equality and is carried by the ambient restriction.
-/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory

/-- Transport in the strict fiber reads as ordinary transport.
API for the comparison of Theorem 7.6 with the fixed data and
restriction equalities of Construction 7.5. -/
theorem fiberCastVal {C E : Type*} [Category* C] [Category* E]
    {p : C ⥤ E} {d : E} {A B : p.Fiber d} (e : A = B) :
    (eqToHom e).val = eqToHom (congrArg Subtype.val e) := by
  cases e
  rfl

/-- Reading a coefficient image of a context equality uses naturality of
the original refix, including its own two endpoint identifications.
API for the comparison of Theorem 7.6 with the fixed data and
restriction equalities of Construction 7.5. -/
theorem refixMapCast {B C E : Type*} [Category* B] [Category* C] [Category* E]
    {p : C ⥤ E} {d : E} {F : B ⥤ C} {G : B ⥤ p.Fiber d}
    (a : F ≅ G ⋙ Functor.Fiber.fiberInclusion) {X Y : B} (e : X = Y) :
    a.hom.app X ≫ (G.map (eqToHom e)).val =
      eqToHom (congrArg F.obj e) ≫ a.hom.app Y := by
  cases e
  simp only [eqToHom_refl, Functor.map_id, Category.id_comp]
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Naturality of the comparison induced by the equality of two restrictions.
API for the comparison of Theorem 7.6 with the fixed data and
restriction equalities of Construction 7.5. -/
private theorem restrictCast {C D : Type*} [Category* C] [Category* D]
    {P Q : D ⥤ C} (same : P = Q) {X Y : D} (r : X ⟶ Y) :
    P.map r ≫ eqToHom (Functor.congr_obj same Y) =
      eqToHom (Functor.congr_obj same X) ≫ Q.map r := by
  simpa only [eqToHom_app] using (eqToHom same : P ⟶ Q).naturality r

/-- At the identity context the mixed comparison is determined by the
two canonical transports, even when the coefficient image was refixed.
API for the comparison of Theorem 7.6 with the fixed data and
restriction equalities of Construction 7.5. -/
theorem refixedRestrictionId {C : Type*} [Category* C] (P : C ⥤ C) (same : P = 𝟭 C)
    {A B X Y : C} (a : A ≅ B) (r : X ⟶ Y) (c : B ⟶ P.obj Y) (k : B ⟶ Y)
    {p : A = P.obj X} {q : A = X}
    {last : P.obj Y ⟶ Y} (readLast : last = eqToHom (Functor.congr_obj same Y))
    (first : a.hom ≫ c = eqToHom p ≫ P.map r)
    (castSquare : a.hom ≫ k = eqToHom q ≫ r) :
    k = c ≫ last := by
  rw [readLast]
  apply (Iso.cancel_iso_hom_left a _ _).1
  rw [castSquare, ← Category.assoc, first, Category.assoc, restrictCast same r,
    eqToHom_trans_assoc]
  rfl

/-- The two mixed squares pasted along supported restrictions give the
square of the composite, with the original context transports at both ends.
API for the comparison of Theorem 7.6 with the fixed data and
restriction equalities of Construction 7.5. -/
theorem refixedRestrictionComp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : D ⥤ C) (Q : E ⥤ D) (R : E ⥤ C) (same : Q ⋙ P = R)
    {A B A' B' : C} {X Y : D} {U V : E}
    (a : A ≅ B) (a' : A' ⟶ B') (b : X ⟶ Y) (r : U ⟶ V)
    (c : B ⟶ P.obj Y) (d : Y ⟶ Q.obj V) (e : B' ⟶ R.obj V) (k : B ⟶ B')
    {last : P.obj (Q.obj V) ⟶ R.obj V}
    (readLast : last = eqToHom (Functor.congr_obj same V))
    {p : A = P.obj X} {q : X = Q.obj U} {s : A' = R.obj U} {w : A = A'}
    (first : a.hom ≫ c = eqToHom p ≫ P.map b)
    (second : b ≫ d = eqToHom q ≫ Q.map r)
    (direct : a' ≫ e = eqToHom s ≫ R.map r)
    (castSquare : a.hom ≫ k = eqToHom w ≫ a') :
    k ≫ e = c ≫ P.map d ≫ last := by
  rw [readLast]
  have slide : P.map (Q.map r) ≫ eqToHom (Functor.congr_obj same V) =
      eqToHom (Functor.congr_obj same U) ≫ R.map r := restrictCast same r
  apply (Iso.cancel_iso_hom_left a _ _).1
  rw [← Category.assoc, castSquare, Category.assoc, direct, ← Category.assoc a.hom c,
    first, Category.assoc, ← Category.assoc (P.map b), ← P.map_comp, second,
    P.map_comp, eqToHom_map, Category.assoc (eqToHom (congrArg P.obj q)), slide]
  simp only [eqToHom_trans_assoc]

end SHIGURE.PolynomialRealizations.FixedShared
