import Formal.SHIGURE.Part4.DeformationsObstructions.SiteGlue
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplex

/-! # The degree-zero group of the site cover in Theorem 12.13 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})
variable {J : GrothendieckTopology C}
  (hU : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)
  (hM : Presheaf.IsSheaf J (M ⋙ forget Ab))

/-- Global sections give precisely the compatible zero cochains. -/
def matchingEquiv (cover : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)
    (sheaf : Presheaf.IsSheaf J (M ⋙ forget Ab)) :
    M.obj (op W) ≃+ (delta N M 0).ker := by
  let f : M.obj (op W) →+ (delta N M 0).ker :=
    ((encode N M).comp (localize M)).codRestrict _ (local_closed N M)
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    apply separated M cover sheaf
    have h' : encode N M (localize M x) = encode N M (localize M y) :=
      congrArg Subtype.val h
    exact Function.LeftInverse.injective (decode_encode N M) h'
  · intro x
    obtain ⟨y,e,_⟩ := glue N M cover sheaf (decode N M x.val) (by
      rw [encode_decode]; exact x.property)
    exact ⟨y,Subtype.ext ((congrArg (encode N M) e).trans (encode_decode N M x.val))⟩

/-- The degree-zero isomorphism in Theorem 12.13, using the cover and sheaf hypotheses
for unique gluing. It sends a section to the class of its restrictions. -/
def global (cover : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)
    (sheaf : Presheaf.IsSheaf J (M ⋙ forget Ab)) :
    M.obj (op W) ≃+ H N M 0 :=
  (matchingEquiv N M cover sheaf).trans (zeroEquiv N M)

/-- Evaluate the global comparison on the actual section. -/
theorem global_apply (x : M.obj (op W)) :
    global N M hU hM x = classOf N M 0 ⟨_,local_closed N M x⟩ := rfl

end SHIGURE.SiteCech
