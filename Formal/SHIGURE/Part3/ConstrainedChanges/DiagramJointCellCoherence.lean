import Formal.SHIGURE.Part3.ConstrainedChanges.ExpandedEndpointTransport
import Mathlib.CategoryTheory.Whiskering

/-! # Naturality of original diagram comparison cells -/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe dcB dhB dcF dhF dcG dhG dcH dhH

section OriginalDiagramCellCalculations
variable {B : Type dcB} [Category.{dhB} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{dhF,dcF}}
  {G : Pseudofunctor (LocallyDiscrete B) Cat.{dhG,dcG}}
  {H : Pseudofunctor (LocallyDiscrete B) Cat.{dhH,dcH}}

/-- Paste two original pointwise isomorphisms after their coefficient
naturality equations have been derived from their original generating data. -/
theorem originalDiagramCell_vertical
    (L M N : FamilyComparison F G)
    (η : ∀ a, L.app a ≅ M.app a) (θ : ∀ a, M.app a ≅ N.app a)
    (hη : ∀ {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)),
      (L.naturality f).hom.app x ≫ (G.map f.toLoc).toFunctor.map ((η a).hom.app x) =
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫ (M.naturality f).hom.app x)
    (hθ : ∀ {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)),
      (M.naturality f).hom.app x ≫ (G.map f.toLoc).toFunctor.map ((θ a).hom.app x) =
        (θ b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫ (N.naturality f).hom.app x)
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    (L.naturality f).hom.app x ≫
        (G.map f.toLoc).toFunctor.map ((η a ≪≫ θ a).hom.app x) =
      (η b ≪≫ θ b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        (N.naturality f).hom.app x := by
  change (L.naturality f).hom.app x ≫
      (G.map f.toLoc).toFunctor.map ((η a).hom.app x ≫ (θ a).hom.app x) =
    ((η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
      (θ b).hom.app ((F.map f.toLoc).toFunctor.obj x)) ≫
        (N.naturality f).hom.app x
  rw [Functor.map_comp, ← Category.assoc, hη f x, Category.assoc, hθ f x]
  exact (Category.assoc _ _ _).symm

/-- Read the inverse of the same original isomorphism by cancellation,
without introducing an independently assumed inverse naturality law. -/
theorem originalDiagramCell_inverse
    (L M : FamilyComparison F G) (η : ∀ a, L.app a ≅ M.app a)
    (hη : ∀ {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)),
      (L.naturality f).hom.app x ≫ (G.map f.toLoc).toFunctor.map ((η a).hom.app x) =
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫ (M.naturality f).hom.app x)
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    (M.naturality f).hom.app x ≫ (G.map f.toLoc).toFunctor.map ((η a).inv.app x) =
      (η b).inv.app ((F.map f.toLoc).toFunctor.obj x) ≫ (L.naturality f).hom.app x := by
  apply (cancel_epi ((η b).hom.app ((F.map f.toLoc).toFunctor.obj x))).1
  rw [← Category.assoc, ← hη f x]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  rw [@CategoryTheory.Functor.map_id (G.obj (.mk a)) (Cat.str (G.obj (.mk a)))
    (G.obj (.mk b)) (Cat.str (G.obj (.mk b))) (G.map f.toLoc).toFunctor ((L.app a).obj x)]
  exact @CategoryTheory.Category.comp_id (G.obj (.mk b)) (Cat.str (G.obj (.mk b))) _ _ _

/-- Whisker the original readout equation by the existing target reader;
its coefficient naturality follows from that reader's own naturality. -/
theorem originalDiagramCell_whiskerRight
    (L M : FamilyComparison F G) (R : FamilyComparison G H)
    (η : ∀ a, L.app a ≅ M.app a)
    (hη : ∀ {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)),
      (L.naturality f).hom.app x ≫ (G.map f.toLoc).toFunctor.map ((η a).hom.app x) =
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫ (M.naturality f).hom.app x)
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    ((L.comp R).naturality f).hom.app x ≫
        (H.map f.toLoc).toFunctor.map
          ((Functor.isoWhiskerRight (η a) (R.app a)).hom.app x) =
      (Functor.isoWhiskerRight (η b) (R.app b)).hom.app
        ((F.map f.toLoc).toFunctor.obj x) ≫ ((M.comp R).naturality f).hom.app x := by
  have nr := (R.naturality f).hom.naturality ((η a).hom.app x)
  dsimp only [Functor.comp_map] at nr
  change ((R.app b).map ((L.naturality f).hom.app x) ≫
      (R.naturality f).hom.app ((L.app a).obj x)) ≫
        (H.map f.toLoc).toFunctor.map ((R.app a).map ((η a).hom.app x)) =
    (R.app b).map ((η b).hom.app ((F.map f.toLoc).toFunctor.obj x)) ≫
      ((R.app b).map ((M.naturality f).hom.app x) ≫
        (R.naturality f).hom.app ((M.app a).obj x))
  rw [Category.assoc, ← nr, ← Category.assoc, ← (R.app b).map_comp,
    hη f x, (R.app b).map_comp, Category.assoc]

/-- Whisker the original reader counit or shape equation by the same
original record readout, preserving every original comparison component. -/
theorem originalDiagramCell_whiskerLeft
    (R : FamilyComparison F G) (L M : FamilyComparison G H)
    (η : ∀ a, L.app a ≅ M.app a)
    (hη : ∀ {a b : B} (f : a ⟶ b) (x : G.obj (.mk a)),
      (L.naturality f).hom.app x ≫ (H.map f.toLoc).toFunctor.map ((η a).hom.app x) =
        (η b).hom.app ((G.map f.toLoc).toFunctor.obj x) ≫ (M.naturality f).hom.app x)
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    ((R.comp L).naturality f).hom.app x ≫
        (H.map f.toLoc).toFunctor.map ((Functor.isoWhiskerLeft (R.app a) (η a)).hom.app x) =
      (Functor.isoWhiskerLeft (R.app b) (η b)).hom.app
        ((F.map f.toLoc).toFunctor.obj x) ≫ ((R.comp M).naturality f).hom.app x := by
  have nr := (η b).hom.naturality ((R.naturality f).hom.app x)
  dsimp only [Functor.comp_obj] at nr
  change ((L.app b).map ((R.naturality f).hom.app x) ≫
      (L.naturality f).hom.app ((R.app a).obj x)) ≫
        (H.map f.toLoc).toFunctor.map ((η a).hom.app ((R.app a).obj x)) =
    (η b).hom.app ((R.app b).obj ((F.map f.toLoc).toFunctor.obj x)) ≫
      ((M.app b).map ((R.naturality f).hom.app x) ≫
        (M.naturality f).hom.app ((R.app a).obj x))
  rw [Category.assoc, hη f ((R.app a).obj x), ← Category.assoc, nr, Category.assoc]

end OriginalDiagramCellCalculations

universe drB drHB drU drV drD drHD
section OriginalDiagramReaderCounit
variable {B : Type drB} [Category.{drHB} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{drV,drU})
  (D : B → Cat.{drHD,drD}) (e : ∀ a, (D a : Type _) ≌ (F.obj (.mk a) : Type _))

/-- The original reader counits compare restoration followed by evaluation
with the same original semantic transport. The equation is proved in abstract
categories before substituting any concrete diagram or model family. -/
theorem originalDiagramReaderCounit_naturality
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    (((equivalentFiberRestoration F D e).comp
      (equivalentFiberEvaluation F D e)).naturality f).hom.app x ≫
        (F.map f.toLoc).toFunctor.map ((e a).counitIso.hom.app x) =
      (e b).counitIso.hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        ((FamilyComparison.identity F).naturality f).hom.app x := by
  change ((e b).functor.map ((e b).inverse.map
      ((F.map f.toLoc).toFunctor.map ((e a).counitIso.inv.app x))) ≫
        (e b).counitIso.hom.app ((F.map f.toLoc).toFunctor.obj
          ((e a).functor.obj ((e a).inverse.obj x)))) ≫
      (F.map f.toLoc).toFunctor.map ((e a).counitIso.hom.app x) =
    (e b).counitIso.hom.app ((F.map f.toLoc).toFunctor.obj x) ≫ 𝟙 _
  have nr := (e b).counitIso.hom.naturality
    ((F.map f.toLoc).toFunctor.map ((e a).counitIso.inv.app x))
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at nr
  rw [nr, Category.assoc, ← (F.map f.toLoc).toFunctor.map_comp, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [@CategoryTheory.Functor.map_id (F.obj (.mk a)) (Cat.str (F.obj (.mk a)))
    (F.obj (.mk b)) (Cat.str (F.obj (.mk b))) (F.map f.toLoc).toFunctor x]

end OriginalDiagramReaderCounit

end SHIGURE.ConstrainedChanges
