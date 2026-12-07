import Formal.SHIGURE.Part3.ConstrainedChanges.NativeJointCoherence
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback

/-! # Native joint comparisons on entire model categories

The existing native square is sent through the same checked total lift and
CoGrothendieck composition comparisons. This module introduces no replacement
model category or coefficient action.
-/

universe c hc d hd
universe c₀ c₁ c₂ c₃ h₀ h₁ h₂ h₃
noncomputable section
namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open CategoryTheory SHIGURE.SemanticChanges CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section TotalSquareLift

variable {I : Type d} [Category.{hd} I]

/-- Lift a square at four abstract native model rows before specializing the mode or its selected contexts. -/
def totalSquare {A B C D : TheorySemantics.{d,hd,c,hc} I}
    (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D)
    (square : α ≫ β ≅ γ ≫ δ) :
    CoGrothendieck.map α ⋙ CoGrothendieck.map β ≅
      CoGrothendieck.map γ ⋙ CoGrothendieck.map δ :=
  (CoGrothendieck.mapCompIso α β).symm ≪≫
    (totalHomMap A D).mapIso square ≪≫ CoGrothendieck.mapCompIso γ δ

end TotalSquareLift

open CategoryTheory.Limits

section JointGeneralEvaluationPresentation
variable {S : Type c₀} [Category.{h₀} S] {C : Type c₁} [Category.{h₁} C]
  {E : Type c₂} [Category.{h₂} E] {W : Type c₃} [Category.{h₃} W]
  (e : S ≌ C) (evaluation : C ⥤ E) (selector : W ⥤ E)

/-- The inverse presentation compares evaluation through the actual original counit. -/
private def jointEvaluationCounitIso :
    e.inverse ⋙ (e.functor ⋙ evaluation) ≅ evaluation ⋙ 𝟭 E :=
  NatIso.ofComponents (fun x => evaluation.mapIso (e.counitIso.app x)) (by
    intro x y f
    change evaluation.map ((e.inverse ⋙ e.functor).map f) ≫
        evaluation.map (e.counitIso.hom.app y) =
      evaluation.map (e.counitIso.hom.app x) ≫ evaluation.map f
    rw [← evaluation.map_comp, ← evaluation.map_comp]
    exact congrArg evaluation.map (e.counitIso.hom.naturality f))

/-- An arbitrary selector is pulled back along the same endpoint equivalence, preserving its actual witness object and comparison. -/
def nativeJointEvaluatedPresentation :
    CategoricalPullback (e.functor ⋙ evaluation) selector ≌
      CategoricalPullback evaluation selector where
  functor := pullbackMap e.functor (𝟭 _) (𝟭 _) (Iso.refl _) (Iso.refl _)
  inverse := pullbackMap e.inverse (𝟭 _) (𝟭 _)
    (jointEvaluationCounitIso e evaluation) (Iso.refl _)
  unitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.unitIso.app x.fst) (Iso.refl _) (by
      simp [pullbackMap, jointEvaluationCounitIso]
      rw [← Category.assoc, ← evaluation.map_comp, e.functor_unit_comp,
        evaluation.map_id, Category.id_comp]))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.unitIso.hom.naturality f.fst
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  counitIso := NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso (e.counitIso.app x.fst) (Iso.refl _) (by
      simp [pullbackMap, jointEvaluationCounitIso]))
    (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact e.counitIso.hom.naturality f.fst
      · change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)
  functor_unitIso_comp := by
    intro x
    apply CategoricalPullback.hom_ext
    · exact e.functor_unit_comp x.fst
    · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      simp

end JointGeneralEvaluationPresentation

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport

namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite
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

universe dsB dsHB dsF dsHF dsU dsHU dsM dsHM dsN dsHN
section OriginalDiagramInverseNaturality
variable {B : Type dsB} [Category.{dsHB} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{dsHF,dsF}}
  {U : Pseudofunctor (LocallyDiscrete B) Cat.{dsHU,dsU}}
  {M : Pseudofunctor (LocallyDiscrete B) Cat.{dsHM,dsM}}
  {N : Pseudofunctor (LocallyDiscrete B) Cat.{dsHN,dsN}}
  (K : FamilyComparison F U) (A : FamilyComparison F M)
  (A' : FamilyComparison U N) (H : FamilyComparison M N)
  (η : ∀ a, A.app a ⋙ H.app a ≅ K.app a ⋙ A'.app a)

/-- The original pointwise naturality equation gives the inverse-naturality
form used by the existing cospan constructor, by the same two iso inverses. -/
theorem originalDiagramCell_sixFace
    (hn : ∀ {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)),
      ((A.comp H).naturality f).hom.app x ≫
          (N.map f.toLoc).toFunctor.map ((η a).hom.app x) =
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
          ((K.comp A').naturality f).hom.app x)
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    (H.app b).map ((A.naturality f).inv.app x) ≫
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        (A'.app b).map ((K.naturality f).hom.app x) =
      (H.naturality f).hom.app ((A.app a).obj x) ≫
        (N.map f.toLoc).toFunctor.map ((η a).hom.app x) ≫
        (A'.naturality f).inv.app ((K.app a).obj x) := by
  have h := hn f x
  change ((H.app b).map ((A.naturality f).hom.app x) ≫
      (H.naturality f).hom.app ((A.app a).obj x)) ≫
      (N.map f.toLoc).toFunctor.map ((η a).hom.app x) =
    (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
      ((A'.app b).map ((K.naturality f).hom.app x) ≫
        (A'.naturality f).hom.app ((K.app a).obj x)) at h
  have twice := congrArg (fun γ =>
    (H.app b).map ((A.naturality f).inv.app x) ≫ γ ≫
      (A'.naturality f).inv.app ((K.app a).obj x)) h
  have normal := twice.symm
  dsimp only [Functor.comp_obj, Functor.id_obj] at normal
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, Iso.hom_inv_id_app] at normal
  change
    (H.app b).map ((A.naturality f).inv.app x) ≫
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        (A'.app b).map ((K.naturality f).hom.app x) ≫
        𝟙 ((A'.app b).obj ((U.map f.toLoc).toFunctor.obj ((K.app a).obj x))) =
      (H.app b).map (𝟙 ((M.map f.toLoc).toFunctor.obj ((A.app a).obj x))) ≫
        (H.naturality f).hom.app ((A.app a).obj x) ≫
        (N.map f.toLoc).toFunctor.map ((η a).hom.app x) ≫
        (A'.naturality f).inv.app ((K.app a).obj x) at normal
  rw [@CategoryTheory.Functor.map_id (M.obj (.mk b)) (Cat.str (M.obj (.mk b)))
      (N.obj (.mk b)) (Cat.str (N.obj (.mk b))) (H.app b)
      ((M.map f.toLoc).toFunctor.obj ((A.app a).obj x))] at normal
  calc
    _ = (H.app b).map ((A.naturality f).inv.app x) ≫
          (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
          (A'.app b).map ((K.naturality f).hom.app x) ≫
          𝟙 ((A'.app b).obj ((U.map f.toLoc).toFunctor.obj ((K.app a).obj x))) :=
      congrArg (fun t => (H.app b).map ((A.naturality f).inv.app x) ≫
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫ t)
        (Category.comp_id ((A'.app b).map ((K.naturality f).hom.app x))).symm
    _ = _ := normal
    _ = _ := Category.id_comp _

end OriginalDiagramInverseNaturality

universe dnB dnHB dnF dnHF dnU dnHU dnM dnHM dnN dnHN
section OriginalDiagramReadoutNaturality
variable {B : Type dnB} [Category.{dnHB} B]
  {F : Pseudofunctor (LocallyDiscrete B) Cat.{dnHF,dnF}}
  {U : Pseudofunctor (LocallyDiscrete B) Cat.{dnHU,dnU}}
  {M : Pseudofunctor (LocallyDiscrete B) Cat.{dnHM,dnM}}
  {N : Pseudofunctor (LocallyDiscrete B) Cat.{dnHN,dnN}}
  (K : FamilyComparison F U) (A : FamilyComparison F M)
  (A' : FamilyComparison U N) (H : FamilyComparison M N)
  (η : ∀ a, A.app a ⋙ H.app a ≅ K.app a ⋙ A'.app a)

/-- Read the original six-face equation as the same pointwise naturality
law. Only the original coefficient comparison inverses are cancelled. -/
theorem originalDiagramCell_naturalityOfSixFace
    (hs : ∀ {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)),
      (H.app b).map ((A.naturality f).inv.app x) ≫
          (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
          (A'.app b).map ((K.naturality f).hom.app x) =
        (H.naturality f).hom.app ((A.app a).obj x) ≫
          (N.map f.toLoc).toFunctor.map ((η a).hom.app x) ≫
          (A'.naturality f).inv.app ((K.app a).obj x))
    {a b : B} (f : a ⟶ b) (x : F.obj (.mk a)) :
    ((A.comp H).naturality f).hom.app x ≫
        (N.map f.toLoc).toFunctor.map ((η a).hom.app x) =
      (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        ((K.comp A').naturality f).hom.app x := by
  have twice := congrArg (fun γ =>
    (H.app b).map ((A.naturality f).hom.app x) ≫ γ ≫
      (A'.naturality f).hom.app ((K.app a).obj x)) (hs f x)
  change ((H.app b).map ((A.naturality f).hom.app x) ≫
      (H.naturality f).hom.app ((A.app a).obj x)) ≫
      (N.map f.toLoc).toFunctor.map ((η a).hom.app x) =
    (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
      ((A'.app b).map ((K.naturality f).hom.app x) ≫
        (A'.naturality f).hom.app ((K.app a).obj x))
  have normal := twice.symm
  dsimp only [Functor.comp_obj, Functor.id_obj] at normal
  simp only [Category.assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, Iso.inv_hom_id_app] at normal
  change
    (H.app b).map ((A.naturality f).hom.app x) ≫
        (H.naturality f).hom.app ((A.app a).obj x) ≫
        (N.map f.toLoc).toFunctor.map ((η a).hom.app x) ≫
        𝟙 ((N.map f.toLoc).toFunctor.obj ((A'.app a).obj ((K.app a).obj x))) =
      (H.app b).map (𝟙 ((A.app b).obj ((F.map f.toLoc).toFunctor.obj x))) ≫
        (η b).hom.app ((F.map f.toLoc).toFunctor.obj x) ≫
        (A'.app b).map ((K.naturality f).hom.app x) ≫
        (A'.naturality f).hom.app ((K.app a).obj x) at normal
  rw [@CategoryTheory.Functor.map_id (M.obj (.mk b)) (Cat.str (M.obj (.mk b)))
      (N.obj (.mk b)) (Cat.str (N.obj (.mk b))) (H.app b)
      ((A.app b).obj ((F.map f.toLoc).toFunctor.obj x))] at normal
  calc
    _ = (H.app b).map ((A.naturality f).hom.app x) ≫
          (H.naturality f).hom.app ((A.app a).obj x) ≫
          (N.map f.toLoc).toFunctor.map ((η a).hom.app x) := Category.assoc _ _ _
    _ = (H.app b).map ((A.naturality f).hom.app x) ≫
          (H.naturality f).hom.app ((A.app a).obj x) ≫
          (N.map f.toLoc).toFunctor.map ((η a).hom.app x) ≫
          𝟙 ((N.map f.toLoc).toFunctor.obj ((A'.app a).obj ((K.app a).obj x))) :=
      congrArg (fun t => (H.app b).map ((A.naturality f).hom.app x) ≫
        (H.naturality f).hom.app ((A.app a).obj x) ≫ t)
        (Category.comp_id ((N.map f.toLoc).toFunctor.map ((η a).hom.app x))).symm
    _ = _ := normal
    _ = _ := Category.id_comp _

end OriginalDiagramReadoutNaturality

end SHIGURE.ConstrainedChanges
