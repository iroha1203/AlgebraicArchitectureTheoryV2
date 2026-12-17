import Formal.SHIGURE.Part4.Ariadne.FreezeParameterImage
import Formal.SHIGURE.Part4.Ariadne.ClassifyAutomorphisms

/-! # The actual automorphisms do not shrink with the parameter space -/

noncomputable section
namespace SHIGURE.Ariadne.Freeze
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) {S T : Set L.Candidate} (i : S ⊆ T)

variable {R} {H : Frame K R} (a : Repair H L S)

/-- Identify the automorphisms of a repair with those of its image after
enlargement, through the two degree-zero cocycle groups. -/
def unchanged : Aut a ≃* Aut ((repairInclusion L H i).obj a) :=
  a.autH0Equiv.trans ((AddEquiv.toMultiplicative (L.incH0 R i)).trans
    ((repairInclusion L H i).obj a).autH0Equiv.symm)

/-- This is the map induced by the original functor on repairs. -/
theorem unchanged_apply (f : Aut a) :
    unchanged L i a f = (repairInclusion L H i).mapAut a f := by
  apply ((repairInclusion L H i).obj a).autH0Equiv.injective
  exact (((repairInclusion L H i).obj a).autH0Equiv.apply_symm_apply _).trans
    (congrArg Multiplicative.ofAdd (a.autH0Equiv_mapAut i f).symm)

/-- Every automorphism has zero image in the lost parameter quotient. -/
theorem aut_zero (f : Aut a) :
    parameters L R i (QuotientAddGroup.mk
      ((((repairInclusion L H i).obj a).autH0Equiv (unchanged L i a f)).toAdd.val)) = 0 := by
  apply Subtype.ext
  rw [parameters_apply]
  exact (congrArg (retain L R T (frozen L S T))
    (show L.d0 R T _ = 0 from
      (((repairInclusion L H i).obj a).autH0Equiv (unchanged L i a f)).toAdd.property)).trans
        (map_zero _)

end SHIGURE.Ariadne.Freeze
