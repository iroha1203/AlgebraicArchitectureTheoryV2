import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandAvailable
import Formal.SHIGURE.Part4.Ariadne.TransversalRepair

/-! # Dual supports of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

open Transversal

/-- Theorem 11.12. Pulling back a functional evaluates the original
demand at exactly the value on the subdivided demand. -/
theorem dual_demand {H : Frame K R} (hf : L.P.Fixed H)
    (f : Module.Dual k (Demand.O k (layout e L) F.selection (F.linear k lin))) :
    (F.quotientLine k lin L h).dualMap f (Demand.demand k L R lin hf) =
      f (Demand.demand k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf)) :=
  congrArg f (F.quotient_demand k lin L h hf)

/-- Theorem 11.12. Detection of each candidate, including a
zero-dimensional one, is preserved by dual transport. -/
theorem dual_support (f : Module.Dual k (Demand.O k (layout e L) F.selection (F.linear k lin))) :
    support (Demand.B k (layout e L) F.selection (F.linear k lin)) f =
      scope e L h (support (Demand.B k L R lin) ((F.quotientLine k lin L h).dualMap f)) := by
  ext b
  obtain ⟨d, rfl⟩ := (candidate e L h).surjective b
  rw [mem_scope]
  have eq : ((F.quotientLine k lin L h).dualMap f).comp (Demand.B k L R lin d) =
      f.comp (Demand.B k (layout e L) F.selection (F.linear k lin) (candidate e L h d)) :=
    LinearMap.ext fun a => congrArg f (F.quotient_candidate k lin L h d a)
  exact (iff_of_eq (congrArg (· ≠ 0) eq)).symm

/-- Theorem 11.12. The comparison of detecting functionals applies
to every value of the quotient, without choosing a frame. -/
theorem dual_witnesses (d : Demand.O k L R lin) :
    witnesses (Demand.B k (layout e L) F.selection (F.linear k lin)) (F.quotientLine k lin L h d) =
      scope e L h '' witnesses (Demand.B k L R lin) d := by
  ext U
  constructor
  · rintro ⟨f, det, rfl⟩
    exact ⟨_, ⟨(F.quotientLine k lin L h).dualMap f,
      det, rfl⟩, (F.dual_support k lin L h f).symm⟩
  · rintro ⟨_, ⟨g, det, rfl⟩, rfl⟩
    obtain ⟨f, rfl⟩ := (F.quotientLine k lin L h).dualMap.surjective g
    exact ⟨f, det, F.dual_support k lin L h f⟩

/-- Theorem 11.12. The full family of obstruction supports is
transported by the bijection on names. No finite field is needed. -/
theorem dual_family {H : Frame K R} (hf : L.P.Fixed H) :
    family k (layout e L) F.selection (F.linear k lin) ((F.fixed_iff H L.P).mpr hf) =
      scope e L h '' family k L R lin hf := by
  unfold family
  rw [← F.quotient_demand k lin L h hf, F.dual_witnesses]

end Factor

end SHIGURE.Ariadne.Subdivision
