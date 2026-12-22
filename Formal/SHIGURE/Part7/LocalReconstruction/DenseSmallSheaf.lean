import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
import Mathlib.CategoryTheory.ShrinkYoneda
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! # Small sections on extensions from a large test site (Theorem 22.2a)

## Implementation notes

The rings and schemes of the affine comparison live one universe above
their sets of sections. We first extend a lifted sheaf by the comparison
lemma in the larger universe. The restriction to a small covering family
injects the sections on each test into a small dependent product. We can
therefore shrink the extended sheaf without changing the section sets up
to natural bijection. This also recovers the original universe of the
semantic category of Chapter 4.
-/

namespace SHIGURE.Reconstruction.DenseTests

open CategoryTheory Opposite

universe u

noncomputable section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The object universe is large, but each ambient test admits a small
covering family of arrows from tests in the image. -/
def SmallCovers (G : C ⥤ D) (K : GrothendieckTopology D) : Prop :=
  ∀ U : D, ∃ (I : Type u) (A : I → C) (f : ∀ i, G.obj (A i) ⟶ U),
    Sieve.generate (Presieve.ofArrows _ f) ∈ K U

/-- Raise the section universe while retaining all restriction maps. -/
def lift (P : Sheaf J (Type u)) : Sheaf J (Type (u + 1)) where
  val := P.val ⋙ uliftFunctor.{u + 1}
  cond := by
    rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff]
    exact (isSheaf_iff_isSheaf_of_type _ _).mp P.cond

/-- Shrink a pointwise small sheaf. Its inverse transport is the equivalence
of each original section set with its small representative. -/
def down (Q : Sheaf K (Type (u + 1))) [FunctorToTypes.Small.{u} Q.val] :
    Sheaf K (Type u) where
  val := FunctorToTypes.shrink.{u} Q.val
  cond := by
    rw [isSheaf_iff_isSheaf_of_type]
    refine Presieve.isSheaf_of_nat_equiv (P₁ := Q.val)
      (fun _ => equivShrink.{u} _) ?_ ((isSheaf_iff_isSheaf_of_type _ _).mp Q.cond)
    intro U V f x
    change equivShrink.{u} _ (Q.val.map f.op x) =
      equivShrink.{u} _ (Q.val.map f.op ((equivShrink.{u} _).symm (equivShrink.{u} _ x)))
    rw [Equiv.symm_apply_apply]

section Large

variable (G : C ⥤ D) (P : Sheaf J (Type u)) (Q : Sheaf K (Type (u + 1)))
  (e : G.op ⋙ Q.val ≅ (lift P).val)

/-- A given extension in large sets agrees on the test site with the original
small sections. -/
def sectionEquiv (V : Cᵒᵖ) : Q.val.obj (G.op.obj V) ≃ P.val.obj V :=
  (e.app V).toEquiv.trans Equiv.ulift

/-- The section bijections respect all transport maps. -/
theorem sectionEquiv_naturality {V W : Cᵒᵖ} (g : V ⟶ W) (x : Q.val.obj (G.op.obj V)) :
    sectionEquiv G P Q e W (Q.val.map (G.op.map g) x) =
      P.val.map g (sectionEquiv G P Q e V x) :=
  congrArg ULift.down (FunctorToTypes.naturality _ _ e.hom g x)

include e in
/-- Injectivity of restriction to the covering family proves smallness even
when the collection of all possible refinements is large. -/
theorem small_of_charts (h : SmallCovers G K) :
    FunctorToTypes.Small.{u} Q.val := by
  intro U
  obtain ⟨I, A, f, hf⟩ := h U.unop
  let r : Q.val.obj U → ∀ i, P.val.obj (op (A i)) :=
    fun x i => sectionEquiv G P Q e _ (Q.val.map (f i).op x)
  apply small_of_injective (f := r)
  intro x y he
  have hs : Presieve.IsSheafFor Q.val (Presieve.ofArrows _ f) := by
    rw [Presieve.isSheafFor_iff_generate]
    exact (isSheaf_iff_isSheaf_of_type K Q.val).mp Q.cond _ hf
  apply hs.isSeparatedFor.ext
  rintro _ _ ⟨i⟩
  exact (sectionEquiv G P Q e (op (A i))).injective (congrFun he i)

/-- The shrunken extension restricts to the original sheaf. -/
def downIso [G.IsContinuous J K] [FunctorToTypes.Small.{u} Q.val] :
    (G.sheafPushforwardContinuous (Type u) J K).obj (down Q) ≅ P := by
  apply (sheafToPresheaf J (Type u)).preimageIso
  refine NatIso.ofComponents (fun V =>
    ((equivShrink.{u} (Q.val.obj (G.op.obj V))).symm.trans (sectionEquiv G P Q e V)).toIso) ?_
  intro V W g
  ext x : 1
  change sectionEquiv G P Q e W ((equivShrink.{u} _).symm
    (equivShrink.{u} _ (Q.val.map (G.op.map g) ((equivShrink.{u} _).symm x)))) =
      P.val.map g (sectionEquiv G P Q e V ((equivShrink.{u} _).symm x))
  rw [Equiv.symm_apply_apply, sectionEquiv_naturality]

end Large

variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [G.IsDenseSubsite J K]

/-- Theorem 22.2a for carriers on the full test site. Every small-valued
sheaf extends, with agreement given on each test and each transport. -/
theorem exists_extension (h : SmallCovers G K) (P : Sheaf J (Type u)) :
    ∃ Q : Sheaf K (Type u),
      Nonempty ((G.sheafPushforwardContinuous (Type u) J K).obj Q ≅ P) := by
  let E := Functor.IsDenseSubsite.sheafEquiv G J K (Type (u + 1))
  let Q := E.functor.obj (lift P)
  let e : G.op ⋙ Q.val ≅ (lift P).val :=
    (sheafToPresheaf J (Type (u + 1))).mapIso (E.unitIso.app (lift P)).symm
  letI : FunctorToTypes.Small.{u} Q.val := small_of_charts G P Q e h
  exact ⟨down Q, ⟨downIso G P Q e⟩⟩

/-- The restriction is already fully faithful by density. With small covers
it gives an equivalence in the original section universe. -/
def sheafEquivalence (h : SmallCovers G K) :
    Sheaf K (Type u) ≌ Sheaf J (Type u) := by
  let F := G.sheafPushforwardContinuous (Type u) J K
  letI : F.EssSurj := ⟨exists_extension G J K h⟩
  letI : F.IsEquivalence := {}
  exact F.asEquivalence

end

end SHIGURE.Reconstruction.DenseTests
