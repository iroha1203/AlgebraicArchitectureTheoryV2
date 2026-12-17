import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.PUnit

/-! # Universe transport for the splitting of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Split
universe a

universe b c d

/-- Lift each factor of a pair separately, as required by Four.bundle. -/
def liftPair {A : Type b} {B : Type c} {M : Type d}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] (e : A ≃+ B × M) :
    ULift.{a} A ≃+ ULift.{a} B × ULift.{a} M :=
  AddEquiv.ulift.trans (e.trans (AddEquiv.prodCongr AddEquiv.ulift.symm AddEquiv.ulift.symm))

/-- A term in higher degree has no extra parameter. -/
def liftSingle {A : Type b} {B : Type c}
    [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    ULift.{a} A ≃+ ULift.{a} B × PUnit.{a+1} :=
  AddEquiv.ulift.trans (e.trans (AddEquiv.ulift.symm.trans AddEquiv.prodUnique.symm))

end SHIGURE.Ariadne.Subdivision.Split
