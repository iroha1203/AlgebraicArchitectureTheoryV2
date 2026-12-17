import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverInverse

/-! # Recovering all global repairs in Theorem 11.11 -/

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

variable (S : Set L.Candidate)

/-- Generate a symbolic family from an actual repair over the observed
parameter, retaining all of its local comparisons. -/
def encode : Repair H L S ⥤ Family C v S :=
  Unify.coordinates (chart C v lin e eqn) outside S ⋙ archive C v lin e eqn S

/-- Recover the operation and reidentification data on the whole cover. -/
def decode : Family C v S ⥤ Repair H L S :=
  specialize C v lin e eqn S ⋙ Unify.recover (chart C v lin e eqn) outside cover S

/-- Theorem 11.11. Every original repair, including all its lifts and
reidentifications, is recovered after symbolic generation. -/
theorem encode_decode :
    encode C v lin e eqn outside S ⋙ decode C v lin e eqn outside cover S = 𝟭 _ := by
  change Unify.coordinates (chart C v lin e eqn) outside S ⋙
    (archive C v lin e eqn S ⋙ specialize C v lin e eqn S) ⋙
    Unify.recover (chart C v lin e eqn) outside cover S = _
  rw [archive_specialize]
  exact Unify.coordinates_recover (chart C v lin e eqn) outside cover S

/-- Conversely every compatible symbolic family, with all its private
entries and comparison labels, occurs in this way. -/
theorem decode_encode :
    decode C v lin e eqn outside cover S ⋙ encode C v lin e eqn outside S = 𝟭 _ := by
  change specialize C v lin e eqn S ⋙
    (Unify.recover (chart C v lin e eqn) outside cover S ⋙
      Unify.coordinates (chart C v lin e eqn) outside S) ⋙ archive C v lin e eqn S = _
  rw [Unify.recover_coordinates]
  exact specialize_archive C v lin e eqn S

include lin e eqn outside cover in
/-- Exact existence test for each permission set on the full cover. -/
theorem repair_iff : Nonempty (Repair H L S) ↔ Nonempty (Family C v S) :=
  ⟨Nonempty.map (encode C v lin e eqn outside S).obj,
    Nonempty.map (decode C v lin e eqn outside cover S).obj⟩

end SHIGURE.Ariadne.Symbolic
