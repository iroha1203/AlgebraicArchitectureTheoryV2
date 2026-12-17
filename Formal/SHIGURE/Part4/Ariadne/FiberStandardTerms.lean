import Formal.SHIGURE.Part4.Ariadne.FiberStandardExtension

/-! # Comparing all terms of the two cones for Theorem 11.21 -/

noncomputable section
namespace SHIGURE.Ariadne.Recovery.Cone
open CategoryTheory CochainComplex
universe u

/-- Discard the zero target in degree minus one. -/
def atMinusOne (C D : CochainComplex Ab.{u} ℕ) :
    ((extended D).X (-1) × (extended C).X 0) ≃+ C.X 0 where
  toFun p := readN C 0 p.2
  invFun a := (0, (readN C 0).symm a)
  left_inv p := Prod.ext (negative D 0 p.1).symm ((readN C 0).symm_apply_apply _)
  right_inv a := (readN C 0).apply_symm_apply a
  map_add' p q := map_add (readN C 0) p.2 q.2

/-- Discard both zero summands below degree minus one. -/
def below (C D : CochainComplex Ab.{u} ℕ) (n : ℕ) :
    ((extended D).X (.negSucc (n+1)) × (extended C).X (.negSucc n)) ≃+
      (AddCommGrpCat.of (PUnit.{u+1})) where
  toFun _ := 0
  invFun _ := 0
  left_inv p := Prod.ext (negative D (n+1) p.1).symm (negative C n p.2).symm
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := (zero_add _).symm

/-- Identify the underlying groups in every degree of the cone. -/
def collapse (C D : CochainComplex Ab.{u} ℕ) :
    ∀ i : ℤ, ((extended D).X i × (extended C).X (i+1)) ≃+ term C D i
  | .ofNat n => (readN D n).prodCongr (readN C (n+1))
  | .negSucc 0 => atMinusOne C D
  | .negSucc (n+1) => below C D n

end SHIGURE.Ariadne.Recovery.Cone
