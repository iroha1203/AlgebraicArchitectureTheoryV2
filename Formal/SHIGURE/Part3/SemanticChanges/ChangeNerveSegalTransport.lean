import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveSegal

/-! # Naturality of the all-length Segal equivalence

Theorem 7.7: semantic transport acts on the actual two-fiber product, including
its specified gluing isomorphism. Both the splitting and gluing functors of
the constructed Segal equivalence commute with transport up to explicit
natural isomorphisms, for every chain length.

## Implementation notes

The two legs are transported by their original functors and the gluing
isomorphism by the original core functor. Identity vertex comparisons give
the naturality isomorphisms; the first glued edge uses `Functor.map_comp`.
No naturality or equivalence certificate is an input.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- Transport of Theorem 7.7's genuine two-fiber product, retaining the
specified gluing isomorphism and its comparison condition. -/
def changeNervePairMap (F : C ⥤ D) (n : ℕ) :
    ChangeNervePair C n ⥤ ChangeNervePair D n where
  obj X := ⟨(mapChanges F).obj X.fst, (changeNerveMap F (n + 1)).obj X.snd,
    F.core.mapIso X.iso⟩
  map f := ⟨(mapChanges F).map f.fst, (changeNerveMap F (n + 1)).map f.snd, by
    have h := congrArg (fun k => F.core.map k) f.w
    simpa only [Functor.map_comp] using h⟩
  map_id _ := CategoricalPullback.hom_ext ((mapChanges F).map_id _)
    ((changeNerveMap F (n + 1)).map_id _)
  map_comp f g := CategoricalPullback.hom_ext ((mapChanges F).map_comp _ _)
    ((changeNerveMap F (n + 1)).map_comp _ _)

/-- Readout for transported gluing: simp exposes the original semantic functor. -/
@[simp] theorem changeNervePairMap_gluing (F : C ⥤ D) (n : ℕ)
    (X : ChangeNervePair C n) :
    ((changeNervePairMap F n).obj X).iso.hom.iso.hom =
      F.map X.iso.hom.iso.hom := rfl

/-- A natural isomorphism of transports compares the two transported factors
and respects their actual gluing isomorphisms by its original naturality. -/
def changeNervePairMapIso {F G : C ⥤ D} (e : F ≅ G) (n : ℕ) :
    changeNervePairMap F n ≅ changeNervePairMap G n :=
  NatIso.ofComponents (fun X => CategoricalPullback.mkIso
    ((mapChangesIso e).app X.fst) ((changeNerveMapIso e (n + 1)).app X.snd) (by
      apply Core.hom_ext
      exact (e.hom.naturality X.iso.hom.iso.hom).symm)) (by
    intro X Y f
    apply CategoricalPullback.hom_ext
    · exact (mapChangesIso e).hom.naturality f.fst
    · exact (changeNerveMapIso e (n + 1)).hom.naturality f.snd)

/-- Splitting commutes with semantic transport, on both factors and all
comparisons, at every length. -/
def changeNerveSplitMapIso (F : C ⥤ D) (n : ℕ) :
    changeNerveMap F (n + 2) ⋙ changeNerveSplit D n ≅
      changeNerveSplit C n ⋙ changeNervePairMap F n :=
  NatIso.ofComponents (fun X => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    apply Core.hom_ext
    change 𝟙 _ ≫ F.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp]
    exact F.map_id _)) (by
      intro X Y f
      apply CategoricalPullback.hom_ext
      · apply Core.hom_ext
        apply Arrow.hom_ext
        · change F.map (f.iso.app 0).hom ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f.iso.app 0).hom
          simp only [Category.comp_id, Category.id_comp]
        · change F.map (f.iso.app 1).hom ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f.iso.app 1).hom
          simp only [Category.comp_id, Category.id_comp]
      · apply Core.hom_ext
        apply NatTrans.ext
        funext i
        change F.map (f.iso.app i.succ).hom ≫ 𝟙 _ =
          𝟙 _ ≫ F.map (f.iso.app i.succ).hom
        simp only [Category.comp_id, Category.id_comp])

/-- The inverse Segal functor commutes with transport. Its first edge
commutation is the original functor's preservation of composition, including
the specified intermediate gluing, and every tail comparison is retained. -/
def changeNerveGlueMapIso (F : C ⥤ D) (n : ℕ) :
    changeNerveGlue C n ⋙ changeNerveMap F (n + 2) ≅
      changeNervePairMap F n ⋙ changeNerveGlue D n :=
  NatIso.ofComponents (fun X => Core.isoMk (ComposableArrows.isoMkSucc
    (Iso.refl _) (Iso.refl _) (by
      change F.map (X.fst.of.hom ≫ X.iso.hom.iso.hom) ≫ 𝟙 _ =
        𝟙 _ ≫ (F.map X.fst.of.hom ≫ F.map X.iso.hom.iso.hom)
      simp only [Functor.map_comp, Category.comp_id, Category.id_comp]))) (by
    intro X Y f
    apply Core.hom_ext
    apply ComposableArrows.hom_ext_succ
    · change F.map f.fst.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.fst.iso.hom.left
      simp only [Category.comp_id, Category.id_comp]
    · apply NatTrans.ext
      funext i
      change F.map (f.snd.iso.app i).hom ≫ 𝟙 _ =
        𝟙 _ ≫ F.map (f.snd.iso.app i).hom
      simp only [Category.comp_id, Category.id_comp])

/-- Theorem 7.7: the forward functor of the constructed all-length Segal
category equivalence is natural in every semantic transport functor. -/
def changeNerveSegalStep_naturality (F : C ⥤ D) (n : ℕ) :
    changeNerveMap F (n + 2) ⋙ (changeNerveSegalStep D n).functor ≅
      (changeNerveSegalStep C n).functor ⋙ changeNervePairMap F n :=
  changeNerveSplitMapIso F n

/-- The inverse functor of the same all-length equivalence is natural too. -/
def changeNerveSegalStep_inverse_naturality (F : C ⥤ D) (n : ℕ) :
    (changeNerveSegalStep C n).inverse ⋙ changeNerveMap F (n + 2) ≅
      changeNervePairMap F n ⋙ (changeNerveSegalStep D n).inverse :=
  changeNerveGlueMapIso F n

/-- Segal splitting is also natural in natural isomorphisms of semantic
transport, retaining every component on each side of the two-fiber product. -/
theorem changeNerveSplitMapIso_naturality {F G : C ⥤ D} (e : F ≅ G) (n : ℕ) :
    isoWhiskerRight (changeNerveMapIso e (n + 2)) (changeNerveSplit D n) ≪≫
        changeNerveSplitMapIso G n =
      changeNerveSplitMapIso F n ≪≫
        isoWhiskerLeft (changeNerveSplit C n) (changeNervePairMapIso e n) := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply Arrow.hom_ext
    · change e.hom.app (X.of.obj 0) ≫ 𝟙 _ = 𝟙 _ ≫ e.hom.app (X.of.obj 0)
      simp only [Category.comp_id, Category.id_comp]
    · change e.hom.app (X.of.obj 1) ≫ 𝟙 _ = 𝟙 _ ≫ e.hom.app (X.of.obj 1)
      simp only [Category.comp_id, Category.id_comp]
  · apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change e.hom.app (X.of.obj i.succ) ≫ 𝟙 _ =
      𝟙 _ ≫ e.hom.app (X.of.obj i.succ)
    simp only [Category.comp_id, Category.id_comp]

end SHIGURE.SemanticChanges
