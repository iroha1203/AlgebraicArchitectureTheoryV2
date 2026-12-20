import Formal.SHIGURE.Part6.RepairObservation.Network.Reidentification

/-! # Reading every vertex label of a native solution

## Implementation notes

Use the same ambient vertex vectors as in the forward functor. Equality
of the actual degree-zero differentials verifies that these labels act
on the common equation. Composition of arrows on the fiber uses the
opposite multiplication convention, resolved by commutativity.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction
local notation "Ω" => F.Solutions L k lin C fixed aff S v
local notation "η" => F.solutionsEquiv L k lin same C fixed aff S v

/-- Read a native translation as a vertex of the linear action. -/
def readLabel {x y : Solution (F.frame v) L S} (f : x ⟶ y) :
    vertices L k lin S :=
  ⟨(F.fromVertices same L S v f.b).val, (F.fromVertices same L S v f.b).property⟩

local notation "β" => F.readLabel L k lin same S v

/-- On the ambient array, the entire differential is unchanged. -/
theorem read_target {x y : Solution (F.frame v) L S} (f : x ⟶ y) :
    value ((η).symm y) = value ((η).symm x) + vertexD L k lin S (β f) := by
  apply Subtype.ext
  funext e
  have h := congrFun (congrArg Subtype.val f.target) e
  exact h.trans (congrArg (fun a : (F.op v).A e.2.1 => x.h.val e + a)
    (congrFun (F.fromVertices_d0 same L S v f.b) e).symm)

/-- Return a native arrow with its original endpoints. -/
def readArrow {x y : Solution (F.frame v) L S} (f : x ⟶ y) :
    (η).symm x ⟶ (η).symm y :=
  move _ _ (β f) (F.read_target L k lin same C fixed aff S v f)

local notation "ψ" => F.readArrow L k lin same C fixed aff S v

/-- Reading the arrow retains the native component at each vertex. -/
theorem readArrow_label {x y : Solution (F.frame v) L S} (f : x ⟶ y) (w : V) :
    (label (ψ f)).val w = f.b.val w := rfl

/-- Return all native vertex labels to the common group acting on (21.1). -/
def readNative : Solution (F.frame v) L S ⥤ Ω where
  obj := (η).symm
  map := ψ
  map_id x := by
    apply hom_ext
    apply Subtype.ext
    funext w
    rw [F.readArrow_label, Translation.id_b, label_id]
    rfl
  map_comp f g := by
    apply hom_ext
    rw [label_comp]
    apply Subtype.ext
    funext w
    rw [Submodule.coe_add, Pi.add_apply, F.readArrow_label, F.readArrow_label,
      F.readArrow_label, Translation.comp_b]
    rfl

end SHIGURE.Ariadne.InputFamily
