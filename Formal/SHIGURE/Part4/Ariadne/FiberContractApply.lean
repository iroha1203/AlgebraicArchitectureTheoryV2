import Formal.SHIGURE.Part4.Ariadne.FiberContractData

/-! # Using both recovery criteria on the subdivision functor -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Factor
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

open Recovery HomologicalComplex
variable (a : L.P.Fixed H)

/-- The specified fiber of contraction can be read in the integer cone. -/
def contractReading :
    Reading (F.shrink L h S H) (F.contraction L h S H)
      (actualDefect (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a)) :=
  reading _ _ _ (F.contract_defect L h S H a) _ _ _ (F.contract_read_square L h S H a)
    (read_bijective (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a))
    (read_equivalence (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a)) (read_equivalence L S a)

include a in
/-- Apply the low degree criterion to the contraction itself. -/
theorem contract_equivalence (z : H.Coherent)
    (low : IsIso (homologyMap (F.contraction L h S H) 0) ∧
      IsIso (homologyMap (F.contraction L h S H) 1) ∧ Mono (homologyMap (F.contraction L h S H) 2)) :
    (F.shrink L h S H).IsEquivalence :=
  through_square _ _ _ (F.contract_defect L h S H a) _ _ _ (F.contract_read_square L h S H a)
    (read_equivalence (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a)) (read_equivalence L S a)
    (actual_closed (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a) ((F.coherent_iff H).mpr z)) low

end SHIGURE.Ariadne.Subdivision.Factor
