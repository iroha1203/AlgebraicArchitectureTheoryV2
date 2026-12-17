import Formal.SHIGURE.Part4.Ariadne.FiberContractAfter
import Formal.SHIGURE.Part4.Ariadne.FiberTowerRaised

/-! # Both criteria for the composite with a subdivision -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

open Recovery Subdivision HomologicalComplex
variable {T : Triple p q p' q' X Y} {e : Edge V}
  (F : Subdivision.Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)
  (g : Preserves T H H') (a : L.P.Fixed H) (a' : L.P.Fixed H')

/-- The cone of the composite reads the fiber of the actual composite. -/
def Preserves.afterReading :
    Reading (g.afterRepairs F L h S) (g.after F L h S).raised
      (ULift.up (actualDefect (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a))) :=
  reading _ _ _ (g.after_defect F L h S a a') _ _ _ (g.after_square F L h S a a')
    (raised_read_bijective (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a))
    (raised_read_equivalence (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a))
    (raised_read_equivalence L S a')

include a a' in
/-- Sufficiency in Theorem 11.22 uses only the low degree conditions of
the composite map. No conditions on the intermediate cohomology are needed. -/
theorem Preserves.after_equivalence (z : H.Coherent)
    (low : IsIso (homologyMap (g.after F L h S).raised 0) ∧
      IsIso (homologyMap (g.after F L h S).raised 1) ∧
      Mono (homologyMap (g.after F L h S).raised 2)) :
    (g.afterRepairs F L h S).IsEquivalence :=
  through_square _ _ _ (g.after_defect F L h S a a') _ _ _ (g.after_square F L h S a a')
    (raised_read_equivalence (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a))
    (raised_read_equivalence L S a')
    (congrArg ULift.up (actual_closed (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a)
      ((F.coherent_iff H).mpr z))) low

end SHIGURE.Ariadne.TowerMap
