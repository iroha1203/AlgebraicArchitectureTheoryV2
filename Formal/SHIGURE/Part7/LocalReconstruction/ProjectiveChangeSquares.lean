import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTransport

/-! # Preserving comparisons between changes of presentation

## Implementation notes

We need both directions of the reconstruction square for fixed degree
bounds. Compose the presentation isomorphisms with a specified unit,
compositor or interchange comparison in the semantic category. Proving
the equations here isolates the changing middle presentation from the
actual module indices and makes the same argument available for
coefficient changes and restrictions of declarations.
-/

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable.Transport

open CategoryTheory

noncomputable section

variable {C D E L M N : Type*} [Category C] [Category D] [Category E]
  [Category L] [Category M] [Category N]
  {a : L ⥤ C} {b : M ⥤ D} {c : N ⥤ E} {s : C ⥤ L} {r : D ⥤ M} {t : E ⥤ N}

/-- Transfer a unit using the specified round trip on presentations. -/
def unitComparison (u : a ⋙ s ≅ 𝟭 _) {F : C ⥤ C} (e : F ≅ 𝟭 _) :
    a ⋙ F ⋙ s ≅ 𝟭 _ :=
  changeSquare a e s ≪≫ insertIdentity u

/-- Under assembly the transferred unit has precisely the chosen semantic unit.
The hypothesis is the triangle identifying the two presentation comparisons. -/
theorem unitComparison_map (u : a ⋙ s ≅ 𝟭 _) (p : s ⋙ a ≅ 𝟭 _)
    (triangle : ∀ y, a.map ((insertIdentity u).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y)
    {F : C ⥤ C} (e : F ≅ 𝟭 _) (x : L) :
    a.map ((unitComparison u e).hom.app x) =
      (assemblySquare a F p).hom.app x ≫ e.hom.app (a.obj x) := by
  rw [unitComparison, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, triangle]
  exact assemblySquare_change a e p x

/-- The same unit agrees after reading the original arrow. -/
theorem unitComparison_read (h : a.FullyFaithful) (u : a ⋙ s ≅ 𝟭 _) (p : s ⋙ a ≅ 𝟭 _)
    (triangle : ∀ y, a.map ((insertIdentity u).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y)
    {F : C ⥤ C} (e : F ≅ 𝟭 _) (x : C) :
    (unitComparison u e).hom.app (s.obj x) =
      (readingSquare p F s).hom.app x ≫ s.map (e.hom.app x) := by
  rw [unitComparison, Iso.trans_hom, NatTrans.comp_app, readingSquare_id h u p triangle]
  exact readingSquare_change p e s x

/-- Contract the middle presentation and then apply the specified compositor. -/
def compositeComparison (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (t : E ⥤ N) {J : C ⥤ E} (e : F ⋙ G ≅ J) :
    (a ⋙ F ⋙ r) ⋙ b ⋙ G ⋙ t ≅ a ⋙ J ⋙ t :=
  compositionSquare a F G q t ≪≫ changeSquare a e t

/-- Assembly sends the compositor through the two successive assembly squares. -/
theorem compositeComparison_map (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (p : t ⋙ c ≅ 𝟭 _) {J : C ⥤ E} (e : F ⋙ G ≅ J) (x : L) :
    c.map ((compositeComparison a F G q t e).hom.app x) ≫ (assemblySquare a J p).hom.app x =
      (assemblySquare b G p).hom.app ((a ⋙ F ⋙ r).obj x) ≫
        G.map ((assemblySquare a F q).hom.app x) ≫ e.hom.app (a.obj x) := by
  have w : c.map ((changeSquare a e t).hom.app x) ≫ (assemblySquare a J p).hom.app x =
      (assemblySquare a (F ⋙ G) p).hom.app x ≫ e.hom.app (a.obj x) :=
    assemblySquare_change a e p x
  rw [compositeComparison, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    w, ← Category.assoc, assemblySquare_comp, Category.assoc]

/-- Read the same compositor through the two successive reading squares. -/
theorem compositeComparison_read (p : s ⋙ a ≅ 𝟭 _) (F : C ⥤ D) (G : D ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (t : E ⥤ N) {J : C ⥤ E} (e : F ⋙ G ≅ J) (x : C) :
    (compositeComparison a F G q t e).hom.app (s.obj x) ≫ (readingSquare p J t).hom.app x =
      (b ⋙ G ⋙ t).map ((readingSquare p F r).hom.app x) ≫
        (readingSquare q G t).hom.app (F.obj x) ≫ t.map (e.hom.app x) := by
  have w : (changeSquare a e t).hom.app (s.obj x) ≫ (readingSquare p J t).hom.app x =
      (readingSquare p (F ⋙ G) t).hom.app x ≫ t.map (e.hom.app x) :=
    readingSquare_change p e t x
  rw [compositeComparison, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    w, ← Category.assoc, readingSquare_comp, Category.assoc]

variable {D' M' : Type*} [Category D'] [Category M'] {r' : D' ⥤ M'} {b' : M' ⥤ D'}

/-- Exchange two paths of changes, retaining both intermediate presentations. -/
def interchangeComparison (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ D') (K : D' ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (q' : r' ⋙ b' ≅ 𝟭 _) (t : E ⥤ N) (e : F ⋙ G ≅ H ⋙ K) :
    (a ⋙ F ⋙ r) ⋙ b ⋙ G ⋙ t ≅ (a ⋙ H ⋙ r') ⋙ b' ⋙ K ⋙ t :=
  compositeComparison a F G q t e ≪≫ (compositionSquare a H K q' t).symm

/-- Assembling the interchange gives the original comparison after both
pairs of assembly squares have identified their two endpoints. -/
theorem interchangeComparison_map (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ D') (K : D' ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (q' : r' ⋙ b' ≅ 𝟭 _) (p : t ⋙ c ≅ 𝟭 _) (e : F ⋙ G ≅ H ⋙ K) (x : L) :
    c.map ((interchangeComparison a F G H K q q' t e).hom.app x) ≫
        (assemblySquare b' K p).hom.app ((a ⋙ H ⋙ r').obj x) ≫
          K.map ((assemblySquare a H q').hom.app x) =
      (assemblySquare b G p).hom.app ((a ⋙ F ⋙ r).obj x) ≫
        G.map ((assemblySquare a F q).hom.app x) ≫ e.hom.app (a.obj x) := by
  rw [← assemblySquare_comp a H K q' p x, ← Category.assoc, ← Functor.map_comp,
    interchangeComparison, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact compositeComparison_map a F G q p e x

/-- Reading the same square respects the semantic interchange comparison. -/
theorem interchangeComparison_read (p : s ⋙ a ≅ 𝟭 _) (F : C ⥤ D) (G : D ⥤ E)
    (H : C ⥤ D') (K : D' ⥤ E) (q : r ⋙ b ≅ 𝟭 _) (q' : r' ⋙ b' ≅ 𝟭 _)
    (t : E ⥤ N) (e : F ⋙ G ≅ H ⋙ K) (x : C) :
    (interchangeComparison a F G H K q q' t e).hom.app (s.obj x) ≫
        (b' ⋙ K ⋙ t).map ((readingSquare p H r').hom.app x) ≫
          (readingSquare q' K t).hom.app (H.obj x) =
      (b ⋙ G ⋙ t).map ((readingSquare p F r).hom.app x) ≫
        (readingSquare q G t).hom.app (F.obj x) ≫ t.map (e.hom.app x) := by
  rw [← readingSquare_comp p H K q' t x, interchangeComparison,
    Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_app_assoc]
  exact compositeComparison_read p F G q t e x

open CategoryTheory.Functor

/-- Equality of whole unit comparisons under assembly, including inverses. -/
theorem unitComparison_map_iso (u : a ⋙ s ≅ 𝟭 _) (p : s ⋙ a ≅ 𝟭 _)
    (triangle : ∀ y, a.map ((insertIdentity u).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y)
    {F : C ⥤ C} (e : F ≅ 𝟭 _) :
    isoWhiskerRight (unitComparison u e) a =
      assemblySquare a F p ≪≫ isoWhiskerLeft a e :=
  Iso.ext (NatTrans.ext (funext (unitComparison_map u p triangle e)))

/-- Equality of the two complete unit isomorphisms under reading. -/
theorem unitComparison_read_iso (h : a.FullyFaithful) (u : a ⋙ s ≅ 𝟭 _) (p : s ⋙ a ≅ 𝟭 _)
    (triangle : ∀ y, a.map ((insertIdentity u).hom.app y) =
      (assemblySquare a (𝟭 C) p).hom.app y)
    {F : C ⥤ C} (e : F ≅ 𝟭 _) :
    isoWhiskerLeft s (unitComparison u e) =
      readingSquare p F s ≪≫ isoWhiskerRight e s :=
  Iso.ext (NatTrans.ext (funext (unitComparison_read h u p triangle e)))

/-- Assembly carries the whole composition comparison through the two squares. -/
theorem compositeComparison_map_iso (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (p : t ⋙ c ≅ 𝟭 _) {J : C ⥤ E} (e : F ⋙ G ≅ J) :
    isoWhiskerRight (compositeComparison a F G q t e) c ≪≫ assemblySquare a J p =
      isoWhiskerLeft (a ⋙ F ⋙ r) (assemblySquare b G p) ≪≫
        isoWhiskerRight (assemblySquare a F q) G ≪≫ isoWhiskerLeft a e :=
  Iso.ext (NatTrans.ext (funext (compositeComparison_map a F G q p e)))

/-- The two steps of reading recover the whole semantic compositor. -/
theorem compositeComparison_read_iso (p : s ⋙ a ≅ 𝟭 _) (F : C ⥤ D) (G : D ⥤ E)
    (q : r ⋙ b ≅ 𝟭 _) (t : E ⥤ N) {J : C ⥤ E} (e : F ⋙ G ≅ J) :
    isoWhiskerLeft s (compositeComparison a F G q t e) ≪≫ readingSquare p J t =
      isoWhiskerRight (readingSquare p F r) (b ⋙ G ⋙ t) ≪≫
        isoWhiskerLeft F (readingSquare q G t) ≪≫ isoWhiskerRight e t :=
  Iso.ext (NatTrans.ext (funext (compositeComparison_read p F G q t e)))

/-- Assembly preserves the interchange as an isomorphism of functors. -/
theorem interchangeComparison_map_iso (a : L ⥤ C) (F : C ⥤ D) (G : D ⥤ E)
    (H : C ⥤ D') (K : D' ⥤ E) (q : r ⋙ b ≅ 𝟭 _) (q' : r' ⋙ b' ≅ 𝟭 _)
    (p : t ⋙ c ≅ 𝟭 _) (e : F ⋙ G ≅ H ⋙ K) :
    isoWhiskerRight (interchangeComparison a F G H K q q' t e) c ≪≫
        isoWhiskerLeft (a ⋙ H ⋙ r') (assemblySquare b' K p) ≪≫
          isoWhiskerRight (assemblySquare a H q') K =
      isoWhiskerLeft (a ⋙ F ⋙ r) (assemblySquare b G p) ≪≫
        isoWhiskerRight (assemblySquare a F q) G ≪≫ isoWhiskerLeft a e :=
  Iso.ext (NatTrans.ext (funext (interchangeComparison_map a F G H K q q' p e)))

/-- Reading preserves both directions of the semantic interchange isomorphism. -/
theorem interchangeComparison_read_iso (p : s ⋙ a ≅ 𝟭 _) (F : C ⥤ D) (G : D ⥤ E)
    (H : C ⥤ D') (K : D' ⥤ E) (q : r ⋙ b ≅ 𝟭 _) (q' : r' ⋙ b' ≅ 𝟭 _)
    (t : E ⥤ N) (e : F ⋙ G ≅ H ⋙ K) :
    isoWhiskerLeft s (interchangeComparison a F G H K q q' t e) ≪≫
        isoWhiskerRight (readingSquare p H r') (b' ⋙ K ⋙ t) ≪≫
          isoWhiskerLeft H (readingSquare q' K t) =
      isoWhiskerRight (readingSquare p F r) (b ⋙ G ⋙ t) ≪≫
        isoWhiskerLeft F (readingSquare q G t) ≪≫ isoWhiskerRight e t :=
  Iso.ext (NatTrans.ext (funext (interchangeComparison_read p F G H K q q' t e)))

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable.Transport
