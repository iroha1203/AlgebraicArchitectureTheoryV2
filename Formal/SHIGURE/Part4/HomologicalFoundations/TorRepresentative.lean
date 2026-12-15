import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow

/-!
# The lift formula for the connecting map (Appendix C.8)

Implementation notes. Generalized elements include ordinary elements by
taking the test module to be the ring. The left side depends only on the
class of the cycle. Thus the formula also certifies independence of both lifts.
-/

noncomputable section
namespace SHIGURE.DerivedTensor
open CategoryTheory HomologicalComplex

universe u
variable {R : Type u} [CommRing R] {X A : ModuleCat.{u} R}
  {S : ShortComplex (ModuleCat.{u} R)}

/-- C.10, lift a cycle to the middle term and pull its differential back
along the first map. Its augmentation represents the connecting image. -/
theorem connecting_lift (h : S.ShortExact)
    (z : A ⟶ (model (resolution X) S.X₃).X 1)
    (hz : z ≫ (model (resolution X) S.X₃).d 1 0 = 0)
    (b : A ⟶ (model (resolution X) S.X₂).X 1)
    (hb : b ≫ (modelMap (resolution X) S.g).f 1 = z)
    (a : A ⟶ (model (resolution X) S.X₁).X 0)
    (ha : a ≫ (modelMap (resolution X) S.f).f 0 =
      b ≫ (model (resolution X) S.X₂).d 1 0) :
    (model (resolution X) S.X₃).liftCycles z 0 (by simp) hz ≫
      (model (resolution X) S.X₃).homologyπ 1 ≫
      (torIso (resolution X) S.X₃ 1).inv ≫ connecting X h =
        a ≫ (tensor S.X₁).map ((resolution X).π.f 0) := by
  let P := resolution X
  let L := sequence P S
  have he := (sequence_exact P h).δ_eq 1 0 (by simp) z hz b hb a ha
    ((ComplexShape.down ℕ).next 0) rfl
  rw [connecting_eq, Iso.inv_hom_id_assoc]
  change L.X₃.liftCycles z 0 _ hz ≫ L.X₃.homologyπ 1 ≫
    (sequence_exact P h).δ 1 0 _ ≫ (zeroIso P S.X₁).hom = _
  rw [← Category.assoc _ _ (zeroIso P S.X₁).hom, ← Category.assoc, he, Category.assoc]
  change _ ≫ L.X₁.homologyπ 0 ≫ L.X₁.homologyι 0 ≫ P.fromLeftDerivedZero' (tensor S.X₁) = _
  rw [homology_π_ι_assoc, liftCycles_i_assoc]
  exact congrArg (a ≫ ·) (P.pOpcycles_comp_fromLeftDerivedZero' (tensor S.X₁))

end SHIGURE.DerivedTensor
