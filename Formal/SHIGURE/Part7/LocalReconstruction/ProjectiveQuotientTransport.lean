import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Whiskering

/-! # Comparison isomorphisms across strict reconstruction

## Implementation notes

The functors in a reconstruction may be strict inverses even when
coefficient change has nontrivial unit and composition isomorphisms.
Conjugating a comparison between two semantic changes gives a local one.
The reading and assembly squares use the original strict equalities on
changes. We keep their transports explicit.
-/

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory CategoryTheory.Functor

universe u v w x y z

noncomputable section

variable {A : Type u} {B : Type v} {P : Type w} {Q : Type x}
  [Category.{y} A] [Category.{y} B] [Category.{z} P] [Category.{z} Q]
  (E : A ⥤ P) (I : P ⥤ A) (D : B ⥤ Q) (J : Q ⥤ B)
  {F G : A ⥤ B} {U V : P ⥤ Q}
  (u : U = I ⋙ F ⋙ D) (v : V = I ⋙ G ⋙ D)
  (a : F ≅ G) (b : U ≅ V)
  (h : b = eqToIso u ≪≫ isoWhiskerLeft I (isoWhiskerRight a D) ≪≫ eqToIso v.symm)

include h in
/-- Reading intertwines the two comparison isomorphisms at their original endpoints. -/
theorem reading_transport (p : E ⋙ I = 𝟭 _) (q : E ⋙ U = F ⋙ D) (r : E ⋙ V = G ⋙ D) :
    isoWhiskerLeft E b ≪≫ eqToIso r = eqToIso q ≪≫ isoWhiskerRight a D := by
  subst b U V
  apply Iso.ext
  apply NatTrans.ext
  funext x
  have m := congrArg D.map (a.hom.naturality ((eqToHom p).app x))
  simp only [map_comp, eqToHom_app, eqToHom_map, Functor.id_obj] at m
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, eqToIso.hom, eqToHom_app, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  exact m.symm

include h in
/-- Assembly returns the original comparison after the two endpoint changes. -/
theorem assembly_transport (p : D ⋙ J = 𝟭 _) (q : U ⋙ J = I ⋙ F) (r : V ⋙ J = I ⋙ G) :
    isoWhiskerRight b J ≪≫ eqToIso r = eqToIso q ≪≫ isoWhiskerLeft I a := by
  subst b U V
  apply Iso.ext
  apply NatTrans.ext
  funext x
  have m := (eqToHom p).naturality (a.hom.app (I.obj x))
  simp only [Functor.comp_map, eqToHom_app, Functor.id_map] at m
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, eqToIso.hom, eqToHom_app, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  exact m

section Unit

variable {F₀ : A ⥤ A} {U₀ : P ⥤ P}
    (i : E ⋙ I = 𝟭 A) (j : I ⋙ E = 𝟭 P) (s : U₀ = I ⋙ F₀ ⋙ E)
    (c : F₀ ≅ 𝟭 A) (d : U₀ ≅ 𝟭 P)
    (k : d = eqToIso s ≪≫ isoWhiskerLeft I (isoWhiskerRight c E) ≪≫ eqToIso j)

include i k in
/-- Reading compares the two units with no unitor transports left over. -/
theorem reading_unit_transport (q : E ⋙ U₀ = F₀ ⋙ E) :
    isoWhiskerLeft E d ≪≫ E.rightUnitor =
      eqToIso q ≪≫ isoWhiskerRight c E ≪≫ E.leftUnitor := by
  have t := reading_transport E I E (F := F₀) (G := 𝟭 A) s j.symm c d k i q rfl
  have w := (Iso.trans_refl _).symm.trans t
  exact (congrArg (· ≪≫ E.rightUnitor) w).trans (Iso.trans_assoc _ _ _)

include i k in
/-- The corresponding identity square on the assembled presentations. -/
theorem assembly_unit_transport (q : U₀ ⋙ I = I ⋙ F₀) :
    isoWhiskerRight d I ≪≫ I.leftUnitor =
      eqToIso q ≪≫ isoWhiskerLeft I c ≪≫ I.rightUnitor := by
  have t := assembly_transport I E I (F := F₀) (G := 𝟭 A) s j.symm c d k i q rfl
  have w := (Iso.trans_refl _).symm.trans t
  exact (congrArg (· ≪≫ I.leftUnitor) w).trans (Iso.trans_assoc _ _ _)

end Unit

section Pasting

variable {C : Type u} [Category.{y} C] {L : Type w} [Category.{z} L]
  (K : C ⥤ L) {W : B ⥤ C} {X : Q ⥤ L}

/-- Reassociating two successive reading squares gives the transport on
the composite, as an equality of natural isomorphisms. -/
theorem reading_paste (q : E ⋙ U = F ⋙ D) (r : D ⋙ X = W ⋙ K)
    (t : E ⋙ (U ⋙ X) = (F ⋙ W) ⋙ K) :
    eqToIso t =
    (Functor.associator E U X).symm ≪≫ isoWhiskerRight (eqToIso q) X ≪≫
      Functor.associator F D X ≪≫ isoWhiskerLeft F (eqToIso r) ≪≫
      (Functor.associator F W K).symm := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [eqToIso.hom, Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Iso.symm_hom, associator_hom_app,
    associator_inv_app, Functor.comp_obj, Category.id_comp, Category.comp_id, eqToHom_app,
    eqToHom_map, eqToHom_trans]

variable (N : L ⥤ C)

/-- The corresponding composite transport for the assembly direction. -/
theorem assembly_paste (q : U ⋙ J = I ⋙ F) (r : X ⋙ N = J ⋙ W)
    (t : (U ⋙ X) ⋙ N = I ⋙ (F ⋙ W)) :
    eqToIso t =
    Functor.associator U X N ≪≫ isoWhiskerLeft U (eqToIso r) ≪≫
      (Functor.associator U J W).symm ≪≫ isoWhiskerRight (eqToIso q) W ≪≫
      Functor.associator I F W := by
  apply Iso.ext
  apply NatTrans.ext
  funext x
  simp only [eqToIso.hom, Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    isoWhiskerLeft_hom, whiskerRight_app, whiskerLeft_app, Iso.symm_hom, associator_hom_app,
    associator_inv_app, Functor.comp_obj, Category.id_comp, Category.comp_id, eqToHom_app,
    eqToHom_map, eqToHom_trans]

variable {F' : A ⥤ C} {U' : P ⥤ L}
  (s : U ⋙ X = I ⋙ (F ⋙ W) ⋙ K) (t : U' = I ⋙ F' ⋙ K)
  (c : F ⋙ W ≅ F') (d : U ⋙ X ≅ U')
  (k : d = eqToIso s ≪≫ isoWhiskerLeft I (isoWhiskerRight c K) ≪≫ eqToIso t.symm)

include k in
/-- The comparison along a composite is the paste of the two reading
squares, with the two given composition isomorphisms on the ends. -/
theorem reading_composite_transport (p : E ⋙ I = 𝟭 _) (q : E ⋙ U = F ⋙ D)
    (r : D ⋙ X = W ⋙ K) (z : E ⋙ U' = F' ⋙ K) :
    isoWhiskerLeft E d ≪≫ eqToIso z =
    (Functor.associator E U X).symm ≪≫ isoWhiskerRight (eqToIso q) X ≪≫
      Functor.associator F D X ≪≫ isoWhiskerLeft F (eqToIso r) ≪≫
      (Functor.associator F W K).symm ≪≫ isoWhiskerRight c K := by
  have m : E ⋙ (U ⋙ X) = (F ⋙ W) ⋙ K := by
    rw [← Functor.assoc, q, Functor.assoc, r, Functor.assoc]
  have a := reading_transport E I K s t c d k p m z
  rw [reading_paste E D K q r m] at a
  simpa only [Iso.trans_assoc] using a

include k in
/-- The pasted assembly diagram is the same comparison in the original category. -/
theorem assembly_composite_transport (p : K ⋙ N = 𝟭 _) (q : U ⋙ J = I ⋙ F)
    (r : X ⋙ N = J ⋙ W) (z : U' ⋙ N = I ⋙ F') :
    isoWhiskerRight d N ≪≫ eqToIso z =
    Functor.associator U X N ≪≫ isoWhiskerLeft U (eqToIso r) ≪≫
      (Functor.associator U J W).symm ≪≫ isoWhiskerRight (eqToIso q) W ≪≫
      Functor.associator I F W ≪≫ isoWhiskerLeft I c := by
  have m : (U ⋙ X) ⋙ N = I ⋙ (F ⋙ W) := by
    rw [Functor.assoc, r, ← Functor.assoc, q, Functor.assoc]
  have a := assembly_transport I K N s t c d k p m z
  rw [assembly_paste I J N q r m] at a
  simpa only [Iso.trans_assoc] using a

end Pasting

end

end SHIGURE.Reconstruction.ProjectiveEquation
