import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingChangeNerveCellTransport

/-! # Reading a retained interchange in the original nerve

## Implementation notes

The two forgetful paths need not be fully faithful. Both comparisons
act by equality transport, so the four edge equalities determine
the entire square after forgetting.
-/

noncomputable section
namespace SHIGURE.SemanticChanges

open CategoryTheory NativeCopyingTotalCellReadout

variable {A B C D W X Y Z : Type*}
  [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* W] [Category* X] [Category* Y] [Category* Z]

/-- Read both steps, keeping the original action on all morphisms. -/
theorem retainedReadPair (l : A ⥤ B) (m : B ⥤ D) (p : A ⥤ W) (q : B ⥤ X) (s : D ⥤ Z)
    (L : W ⥤ X) (M : X ⥤ Z) (hl : l ⋙ q = p ⋙ L) (hm : m ⋙ s = q ⋙ M) :
    (l ⋙ m) ⋙ s = p ⋙ (L ⋙ M) := by
  rw [Functor.assoc, hm, ← Functor.assoc, hl, Functor.assoc]

/-- Theorem 7.7. The actual mixed comparison with nerve compositors. -/
def retainedNerveSquare (l : A ⥤ B) (m : B ⥤ D) (f : A ⥤ C) (g : C ⥤ D)
    (χ : l ⋙ m ≅ f ⋙ g) (n : ℕ) :
    changeNerveMap l n ⋙ changeNerveMap m n ≅ changeNerveMap f n ⋙ changeNerveMap g n :=
  (changeNerveMapComp l m n).symm ≪≫ changeNerveMapIso χ n ≪≫ changeNerveMapComp f g n

/-- Theorem 7.7. Both nerve compositors preserve the equality components. -/
private theorem square_transport (l : A ⥤ B) (m : B ⥤ D) (f : A ⥤ C) (g : C ⥤ D)
    (χ : l ⋙ m ≅ f ⋙ g) (h : isoHomTransport χ) (n : ℕ) :
    isoHomTransport (retainedNerveSquare l m f g χ n) :=
  isoHomTransport_trans (isoHomTransport_symm (changeNerveMapComp_transport l m n))
    (isoHomTransport_trans (changeNerveMapIso_transport h n) (changeNerveMapComp_transport f g n))

/-- Theorem 7.6–7.7. Reading the retained square after either route
uses the same native comparison in all degrees of the change nerve. -/
theorem retainedNerveSquare_readback (l : A ⥤ B) (m : B ⥤ D) (f : A ⥤ C) (g : C ⥤ D)
    (p : A ⥤ W) (q : B ⥤ X) (r : C ⥤ Y) (s : D ⥤ Z)
    (L : W ⥤ X) (M : X ⥤ Z) (F : W ⥤ Y) (G : Y ⥤ Z)
    (hl : l ⋙ q = p ⋙ L) (hm : m ⋙ s = q ⋙ M)
    (hf : f ⋙ r = p ⋙ F) (hg : g ⋙ s = r ⋙ G)
    (χ : l ⋙ m ≅ f ⋙ g) (η : L ⋙ M ≅ F ⋙ G)
    (hχ : isoHomTransport χ) (hη : isoHomTransport η) (n : ℕ) :
    Functor.isoWhiskerRight (retainedNerveSquare l m f g χ n) (changeNerveMap s n) ≪≫
      changeNerveMapIso (eqToIso (retainedReadPair f g p r s F G hf hg)) n =
    changeNerveMapIso (eqToIso (retainedReadPair l m p q s L M hl hm)) n ≪≫
      Functor.isoWhiskerLeft (changeNerveMap p n) (retainedNerveSquare L M F G η n) :=
  isoHomTransport_unique
    (isoHomTransport_trans
      (isoHomTransport_whiskerRight (square_transport l m f g χ hχ n) _)
      (changeNerveMapIso_transport (isoHomTransport_eqToIso _) n))
    (isoHomTransport_trans
      (changeNerveMapIso_transport (isoHomTransport_eqToIso _) n)
      (isoHomTransport_whiskerLeft _ (square_transport L M F G η hη n)))

end SHIGURE.SemanticChanges
