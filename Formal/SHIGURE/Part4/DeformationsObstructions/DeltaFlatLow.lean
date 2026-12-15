import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatSequence
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatOrdinary
import Formal.SHIGURE.Part4.HomologicalFoundations.TorChange

/-! # The low connecting map under flat extension (Theorem 12.9) -/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (X : ModuleCat.{u} R)
  {T : ShortComplex (ModuleCat.{u} R)} (h : T.ShortExact)

/-- Read the low boundary in the right-tensor convention of the resolution. -/
abbrev low {A : Type u} [CommRing A] (Y : ModuleCat.{u} A)
    {U : ShortComplex (ModuleCat.{u} A)} (hu : U.ShortExact) :
    tor Y U.X₃ 1 ⟶ (tensor U.X₁).obj Y :=
  connecting Y hu

/-- Expose the three components before specializing to scalar extension. -/
abbrev imageLow (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.PreservesZeroMorphisms]
    (q : (T.map F).ShortExact) : tor (F.obj X) (F.obj T.X₃) 1 ⟶
      (tensor (F.obj T.X₁)).obj (F.obj X) :=
  low (F.obj X) q

/-- In the square computing Tor₁ of two quotients, the lower horizontal
map is the ordinary tensor identification on the ideal. -/
theorem torChange_connecting :
    (extend R S).map (low X h) ≫ (distribute S X T.X₁).hom =
      (torChange S (resolution X) T.X₃ 1).hom ≫
        imageLow S X (extend R S) (extendExact S h) := by
  have h₁ := torChange_delta S (resolution X) h 0
  rw [delta_independent (resolved S (resolution X)) (resolution ((extend R S).obj X))] at h₁
  have h₂ := torChange_zero S (resolution X) T.X₁
  rw [low, connecting, CategoryTheory.Functor.map_comp]
  exact ((CommSq.mk h₁).horiz_comp (CommSq.mk h₂)).w

end SHIGURE.DerivedTensor.FlatChange
