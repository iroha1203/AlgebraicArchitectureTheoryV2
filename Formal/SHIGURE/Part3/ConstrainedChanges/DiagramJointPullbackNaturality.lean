import Formal.SHIGURE.Part3.ConstrainedChanges.EquivalentFiberFamily
import Mathlib.CategoryTheory.Whiskering

/-! # Naturality equations for the original diagram pullback comparison -/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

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
