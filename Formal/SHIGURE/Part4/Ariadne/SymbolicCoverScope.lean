import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverGlobal

/-! # Permission inclusions in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber Assembly CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {P : Type y} [AddCommGroup P] [Module k P]
variable (C : J → Plan k L R P) (v : P)
  (lin : ∀ (d : Edge V) (t : k) (b : R.A d.1), R.edgeRho d (t • b) = t • R.edgeRho d b)
  (e : L.P.Fixed H)
  (eqn : ∀ i, atValue (C i).sys (C i).par v =
    actual k lin L (C i).O (C i).U H e)
  (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
  (cover : Closed.Covers (fun i => (C i).U))

variable {S T : Set L.Candidate}

/-- Widen the scope on the generated family without evaluating it. -/
def widen (h : S ⊆ T) : Family C v S ⥤ Family C v T where
  obj a :=
    { point := a.point
      allowed := fun i d hd ht => a.allowed i d hd (mt (@h d) ht)
      agree := a.agree }
  map f := { part := f.part, agree := f.agree }
  map_id _ := Comparison.ext fun _ => rfl
  map_comp _ _ := Comparison.ext fun _ => rfl

/-- The scope inclusion uses the very same symbolic values and arrows. -/
theorem specialize_widen (h : S ⊆ T) :
    specialize C v lin e eqn S ⋙ Unify.widen (chart C v lin e eqn) h =
    widen C v h ⋙ specialize C v lin e eqn T := rfl

/-- Theorem 11.11. Restore actual repairs either before or after
enlarging the permission set, with the same operations and arrows. -/
theorem decode_widen (h : S ⊆ T) :
    decode C v lin e eqn outside cover S ⋙ repairInclusion L H h =
    widen C v h ⋙ decode C v lin e eqn outside cover T := by
  change specialize C v lin e eqn S ⋙
    Unify.recover (chart C v lin e eqn) outside cover S ⋙ repairInclusion L H h = _
  rw [← Unify.recover_natural]
  rfl

/-- Formation of the symbolic solution commutes with every scope inclusion. -/
theorem encode_widen (h : S ⊆ T) :
    encode C v lin e eqn outside S ⋙ widen C v h =
    repairInclusion L H h ⋙ encode C v lin e eqn outside T := by
  change Unify.coordinates (chart C v lin e eqn) outside S ⋙
    Unify.widen (chart C v lin e eqn) h ⋙ archive C v lin e eqn T = _
  rw [← CategoryTheory.Functor.assoc, Unify.coordinates_natural]
  rfl

end SHIGURE.Ariadne.Symbolic
