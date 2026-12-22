import Formal.SHIGURE.Part7.LocalReconstruction.AffineTestRestrictions

/-! # Coherence for assembly from a strict reading square

## Implementation notes

The change functor on tests is fixed independently of the equivalence.
To compare two maps of assemblies we apply the faithful reading functor
and cancel the inverse counit on the new tests. The triangle identity
then removes the whole intermediate assembly. This checks the actual
comparison isomorphisms, including when the inverse equivalence is
only a quasi-inverse.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory CategoryTheory.Functor

universe v w

noncomputable section

variable {A B C X Y Z : Type v} [Category.{w} A] [Category.{w} B] [Category.{w} C]
  [Category.{w} X] [Category.{w} Y] [Category.{w} Z]

variable (e : A ≌ X) (d : B ≌ Y) (b : C ≌ Z)
  (F : A ⥤ B) (H : X ⥤ Y) (h : e.functor ⋙ H = F ⋙ d.functor)

/-- Component formula for assembly, retaining the transport from the reading square. -/
theorem assemblySquare_app (x : X) :
    (assemblySquare e d F H h).hom.app x =
      d.inverse.map (H.map (e.counitInv.app x)) ≫
        d.inverse.map ((eqToHom h).app (e.inverse.obj x)) ≫
          d.unitInv.app (F.obj (e.inverse.obj x)) := rfl

/-- The counit identifies the re-read assembly map with restriction of the
original inverse counit, followed by the specified reading comparison. -/
theorem assemblySquare_counit (x : X) :
    d.counitInv.app (H.obj x) ≫ d.functor.map ((assemblySquare e d F H h).hom.app x) =
      H.map (e.counitInv.app x) ≫ (eqToHom h).app (e.inverse.obj x) := by
  rw [assemblySquare_app, map_comp, map_comp, ← Category.assoc, d.counitInv_naturality,
    Category.assoc, ← Category.assoc (d.counitInv.app _), d.counitInv_naturality,
    Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [d.counitInv_functor_comp, Category.comp_id]

/-- On the original models the unit also commutes with coefficient change:
the two routes from a changed model to the change of its round trip agree. -/
theorem assemblySquare_unit (a : A) :
    d.unit.app (F.obj a) ≫ d.inverse.map ((eqToIso h).inv.app a) ≫
      (assemblySquare e d F H h).hom.app (e.functor.obj a) = F.map (e.unit.app a) := by
  have hn : H.map (e.functor.map (e.unit.app a)) ≫
      (eqToHom h).app (e.inverse.obj (e.functor.obj a)) =
      (eqToHom h).app a ≫ d.functor.map (F.map (e.unit.app a)) :=
    (eqToHom h).naturality (e.unit.app a)
  rw [assemblySquare_app, e.counitInv_app_functor, ← Category.assoc (d.inverse.map (H.map _)),
    ← d.inverse.map_comp, hn, d.inverse.map_comp, ← Category.assoc (d.inverse.map _),
    ← Category.assoc (d.inverse.map _), ← d.inverse.map_comp]
  simp only [eqToIso.inv, eqToHom_app, eqToHom_trans, eqToHom_refl, map_id, Category.id_comp]
  rw [← Category.assoc, d.unit_naturality, Category.assoc]
  exact (congrArg (F.map (e.unit.app a) ≫ ·) (d.unitIso.hom_inv_id_app _)).trans
    (Category.comp_id _)

/-- The reading at the identity carries the exact unit comparison on the tables. -/
theorem readingSquare_id (E : A ⥤ X) (U : A ⥤ A) (V : X ⥤ X)
    (q : E ⋙ V = U ⋙ E) (u : U = 𝟭 _) (v : V = 𝟭 _) :
    eqToIso q ≪≫ isoWhiskerRight (eqToIso u) E =
      isoWhiskerLeft E (eqToIso v) := by
  subst U V
  apply Iso.ext
  ext a
  change 𝟙 _ ≫ E.map (𝟙 _) = 𝟙 _
  rw [map_id, Category.id_comp]

/-- Assembly at an identity change agrees with the two prescribed unit comparisons. -/
theorem assemblySquare_id (U : A ⥤ A) (V : X ⥤ X)
    (q : e.functor ⋙ V = U ⋙ e.functor) (u : U = 𝟭 _) (v : V = 𝟭 _) :
    assemblySquare e e U V q ≪≫ isoWhiskerLeft e.inverse (eqToIso u) =
      isoWhiskerRight (eqToIso v) e.inverse := by
  subst U V
  apply Iso.ext
  ext x
  change (assemblySquare e e _ _ q).hom.app x ≫ 𝟙 _ = e.inverse.map (𝟙 _)
  rw [Category.comp_id, assemblySquare_app, e.inverse.map_id]
  change e.inverse.map (e.counitInv.app x) ≫ e.inverse.map (𝟙 _) ≫
    e.unitInv.app (e.inverse.obj x) = 𝟙 _
  rw [e.inverse.map_id, Category.id_comp, e.inverse_counitInv_comp]
  rfl

variable (G : B ⥤ C) (K : Y ⥤ Z) (k : d.functor ⋙ K = G ⋙ b.functor)

/-- Reading the two-stage coefficient change agrees with reading the
composite, with both endpoint transports made explicit. -/
theorem readingSquare_comp (E : A ⥤ X) (D : B ⥤ Y) (L : C ⥤ Z)
    (F : A ⥤ B) (H : X ⥤ Y) (h : E ⋙ H = F ⋙ D)
    (G : B ⥤ C) (K : Y ⥤ Z) (k : D ⋙ K = G ⋙ L)
    (U : A ⥤ C) (V : X ⥤ Z)
    (q : E ⋙ V = U ⋙ L) (u : F ⋙ G = U) (v : H ⋙ K = V) :
    isoWhiskerLeft E (eqToIso v) ≪≫ eqToIso q =
      (Functor.associator E H K).symm ≪≫ isoWhiskerRight (eqToIso h) K ≪≫
        Functor.associator F D K ≪≫ isoWhiskerLeft F (eqToIso k) ≪≫
        (Functor.associator F G L).symm ≪≫ isoWhiskerRight (eqToIso u) L := by
  apply Iso.ext
  ext a
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, isoWhiskerRight_hom,
    whiskerLeft_app, whiskerRight_app, eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans,
    Iso.symm_hom, associator_hom_app, associator_inv_app, Category.id_comp]

/-- The comparison of the composite change equals the pasted comparison
on the two original assembly functors, including the prescribed transports. -/
theorem assemblySquare_comp (U : A ⥤ C) (V : X ⥤ Z)
    (q : e.functor ⋙ V = U ⋙ b.functor) (u : F ⋙ G = U) (v : H ⋙ K = V) :
    isoWhiskerRight (eqToIso v) b.inverse ≪≫ assemblySquare e b U V q =
      isoWhiskerLeft H (assemblySquare d b G K k) ≪≫
        isoWhiskerRight (assemblySquare e d F H h) G ≪≫ isoWhiskerLeft e.inverse (eqToIso u) := by
  subst U V
  apply Iso.ext
  ext x
  let m := (assemblySquare e d F H h).hom.app x
  change b.inverse.map (𝟙 _) ≫ (assemblySquare e b _ _ q).hom.app x =
    (assemblySquare d b G K k).hom.app (H.obj x) ≫ G.map m ≫ 𝟙 _
  rw [map_id, Category.id_comp, Category.comp_id]
  apply b.functor.map_injective
  apply (cancel_epi (b.counitInv.app (K.obj (H.obj x)))).mp
  rw [map_comp, ← Category.assoc, assemblySquare_counit]
  have hn : (eqToHom k).app (d.inverse.obj (H.obj x)) ≫ b.functor.map (G.map m) =
      K.map (d.functor.map m) ≫ (eqToHom k).app (F.obj (e.inverse.obj x)) :=
    ((eqToHom k).naturality m).symm
  rw [Category.assoc, hn, ← Category.assoc, ← K.map_comp]
  have hm := assemblySquare_counit e d F H h x
  change d.counitInv.app _ ≫ d.functor.map m = _ at hm
  rw [hm, map_comp, Category.assoc]
  exact (assemblySquare_counit e b (F ⋙ G) (H ⋙ K) q x).trans
    (congrArg (fun z => K.map (H.map (e.counitInv.app x)) ≫ z) (by
      rw [eqToHom_app, eqToHom_app, eqToHom_app, eqToHom_map, eqToHom_trans]))

end

end SHIGURE.Reconstruction.AffineTests
