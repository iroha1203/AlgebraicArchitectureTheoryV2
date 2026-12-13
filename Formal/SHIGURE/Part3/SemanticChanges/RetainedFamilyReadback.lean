import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyComparison

/-! # Comparison on a retained square from the coherent family -/

noncomputable section
namespace SHIGURE.SemanticChanges

open CategoryTheory SHIGURE.ConstrainedChanges NativeCopyingTotalCellReadout

variable {I A B C D : Type*} [Category* I]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {F : Pseudofunctor (LocallyDiscrete I) Cat}
  {G : Pseudofunctor (LocallyDiscrete I) Cat}

/-- Theorem 7.6–7.7. After reading the two routes the square is
the naturality cell of a single comparison on all coefficient stages.
Its unit and composition are those of the nerve family comparison. -/
theorem retainedFamily_readback (e : FamilyComparison F G) {a b : I} (k : a ⟶ b)
    (l : A ⥤ B) (m : B ⥤ D) (f : A ⥤ C) (g : C ⥤ D)
    (p : A ⥤ F.obj ⟨a⟩) (q : B ⥤ G.obj ⟨a⟩)
    (r : C ⥤ F.obj ⟨b⟩) (s : D ⥤ G.obj ⟨b⟩)
    (hl : l ⋙ q = p ⋙ e.app a) (hm : m ⋙ s = q ⋙ (G.map k.toLoc).toFunctor)
    (hf : f ⋙ r = p ⋙ (F.map k.toLoc).toFunctor) (hg : g ⋙ s = r ⋙ e.app b)
    (χ : l ⋙ m ≅ f ⋙ g) (hχ : isoHomTransport χ)
    (hη : isoHomTransport (e.naturality k).symm) (n : ℕ) :
    Functor.isoWhiskerRight (retainedNerveSquare l m f g χ n) (changeNerveMap s n) ≪≫
      changeNerveMapIso (eqToIso (retainedReadPair f g p r s _ _ hf hg)) n =
    changeNerveMapIso (eqToIso (retainedReadPair l m p q s _ _ hl hm)) n ≪≫
      Functor.isoWhiskerLeft (changeNerveMap p n)
        ((changeNerveFamilyComparison e n).naturality k).symm := by
  have h := retainedNerveSquare_readback l m f g p q r s
    (e.app a) (G.map k.toLoc).toFunctor (F.map k.toLoc).toFunctor (e.app b)
    hl hm hf hg χ (e.naturality k).symm hχ hη n
  rw [changeNerveFamilyComparison_square] at h
  exact h

end SHIGURE.SemanticChanges
