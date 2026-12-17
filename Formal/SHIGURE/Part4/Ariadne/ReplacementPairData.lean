import Formal.SHIGURE.Part4.Ariadne.RegionalScope
import Formal.SHIGURE.Part4.Ariadne.StrictPairEquivalence
import Formal.SHIGURE.Part4.Ariadne.BinaryFull
import Formal.SHIGURE.Part4.Ariadne.BinaryPair
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # The strict pullback of actual repairs in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)

/-- The names of candidates are global. A missing edge has correction zero,
so its coordinate imposes no condition on the piece in question. -/
def values (d : L.Candidate) (a : LocalRepair H L.P U) : R.A d.val.2.1 :=
  a.coord d.val

/-- The allowed subset of Theorem 11.9 tests exactly the operations in the piece. -/
theorem allowed (a : LocalRepair H L.P U) :
    a ∈ StrictPair.allowed (values L H U) S ↔ Regional.Allowed L S a :=
  (Regional.allowed_coord L S a).symm

/-- The strict pullback on the two permitted full subgroupoids.
The two functors to the intersection remember all reidentifications. -/
abbrev Pairs :=
  StrictPair.Pair (Patch.restrict H L.P (U.inter_left W))
    (Patch.restrict H L.P (U.inter_right W))
    (StrictPair.allowed (values L H U) S) (StrictPair.allowed (values L H W) S)

/-- Regard a scoped repair as an unrestricted repair before projecting it. -/
abbrev relax := repairInclusion L H (Set.subset_univ S)

/-- Restrictions of global repairs satisfy the local permission conditions. -/
theorem permitted (a : Repair H L S) :
    LocalRepair.ofGlobal ((relax L H S).obj a) U ∈ StrictPair.allowed (values L H U) S := by
  apply (allowed L H S U _).mpr
  intro d hd hs
  exact (LocalRepair.ofGlobal_op _ U ⟨d.val,hd⟩).trans (a.forbidden d hs)

/-- The object map of the strict comparison. -/
def pair (a : Repair H L S) : Pairs L H S U W :=
  ⟨_,_,permitted L H S U a,permitted L H S W a,Binary.agree _ U W⟩

/-- Projection on objects and arrows, retaining the actual equality of restrictions. -/
def project : Repair H L S ⥤ Pairs L H S U W where
  obj := pair L H S U W
  map f := ⟨(Binary.split H L U W).map ((relax L H S).map f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end SHIGURE.Ariadne.Replacement
