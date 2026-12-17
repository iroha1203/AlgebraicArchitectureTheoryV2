import Formal.SHIGURE.Part4.Ariadne.FiberTowerRaised
import Formal.SHIGURE.Part4.Ariadne.FiberTransferGroups
import Formal.SHIGURE.Part4.Ariadne.FiberTransferTorsor

/-! # The three cone groups for actual comparisons at every scope -/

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

open Recovery ConstrainedChanges
variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (e : L.P.Fixed H) (e' : L.P.Fixed H')
  (k : Repair H' L S)


/-- An actual repair lifts with a chosen reidentification precisely when
its marked cone obstruction is zero. -/
theorem Preserves.recover_iff (z : H.Coherent) :
    Nonempty (EndpointFiber (h.repairs L S) k) ↔
      Recovery.Cone.obstruction (h.raised L S) (congrArg ULift.up (actual_closed L S e z))
        ((h.raisedReading L S e e').target.obj k) = 0 :=
  (h.raisedReading L S e e').nonempty_iff k (congrArg ULift.up (actual_closed L S e z))

/-- The actual classes, including their endpoint identifications, form
a torsor under degree zero cohomology when a lift exists. -/
def Preserves.fiberTorsor (a : Nonempty (EndpointFiber (h.repairs L S) k)) :
    AddTorsor ((Recovery.Cone.complex (h.raised L S)).homology 0)
      (Quotient (isIsomorphicSetoid (EndpointFiber (h.repairs L S) k))) :=
  (h.raisedReading L S e e').torsor k a

/-- At every lift the degree minus one group recovers all automorphisms. -/
def Preserves.fiberAut (x : EndpointFiber (h.repairs L S) k) :
    Aut x ≃* Multiplicative ((Recovery.Cone.complex (h.raised L S)).homology (-1)) :=
  (h.raisedReading L S e e').automorphisms k x

end SHIGURE.Ariadne.TowerMap
