import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part2.Realizations.PositiveSheaves

/-! # Reconstructing the relation and domain subsheaves (Theorem 22.2a)

## Implementation notes

Each membership query includes the test and the tested section. The two
requirements on answers are preservation under further transport and
descent on a covering family. The latter uses the actual sections of the
assembled tuple sheaf, so it requires no additional gluing data.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory Opposite

universe u v w

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}

/-- All finite sets of queries about membership in a specified relation or domain. -/
abbrev MembershipTable (F : Sheaf J (Type u)) :=
  Tables (fun _ : Σ U : Cᵒᵖ, F.val.obj U => Prop)

/-- Read the answer at a single test and section. -/
def accepts {F : Sheaf J (Type u)} (a : MembershipTable F) (U : Cᵒᵖ) (x : F.val.obj U) : Prop :=
  a.value ⟨U, x⟩

/-- The conditions on a relation table. They also govern each partial domain. -/
def LocalMembership {F : Sheaf J (Type u)} (a : MembershipTable F) : Prop :=
  (∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (x : F.val.obj U),
    accepts a U x → accepts a V (F.val.map f x)) ∧
  (∀ (U : Cᵒᵖ) (x : F.val.obj U) (S : Sieve U.unop), S ∈ J U.unop →
    (∀ ⦃V : C⦄ (f : V ⟶ U.unop), S f → accepts a (op V) (F.val.map f.op x)) →
      accepts a U x)

/-- Finite membership tables satisfying forward transport and locality. -/
abbrev Subtable (F : Sheaf J (Type u)) := {a : MembershipTable F // LocalMembership (F := F) a}

namespace Subtable

variable {F : Sheaf J (Type u)}

/-- Membership obtained from singleton queries. -/
def mem (d : Subtable F) (U : Cᵒᵖ) (x : F.val.obj U) : Prop := accepts d.val U x

/-- The forward-transport equation gives a subfunctor. -/
def carrier (d : Subtable F) : Subfunctor F.val where
  obj U := {x | mem d U x}
  map := by
    intro U V f x hx
    exact d.property.1 f x hx

/-- Local membership now gives gluing of satisfying sections. -/
def assemble (d : Subtable F) : SheafPredicate F where
  carrier := carrier d
  isSheaf := by
    apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type J F.val).mp F.cond)).mpr
    intro U x h
    exact d.property.2 U x ((carrier d).sieveOfSection x) h (fun _ _ hf => hf)

/-- Every assembled predicate has precisely the specified sections. -/
theorem mem_assemble (d : Subtable F) (U : Cᵒᵖ) (x : F.val.obj U) :
    x ∈ (assemble d).carrier.obj U ↔ mem d U x := Iff.rfl

/-- Record all finite membership tables of an arbitrary subsheaf. -/
def read (P : SheafPredicate F) : Subtable F := by
  refine ⟨Tables.read fun i => i.2 ∈ P.carrier.obj i.1, ?_, ?_⟩
  · intro U V f x hx
    exact P.carrier.map f hx
  · intro U x S hS hs
    apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type J F.val).mp F.cond)).mp P.isSheaf
    exact J.superset_covering (by intro V f hf; exact hs f hf) hS

/-- Singleton readout returns the original membership bit. -/
theorem mem_read (P : SheafPredicate F) (U : Cᵒᵖ) (x : F.val.obj U) :
    mem (read P) U x ↔ x ∈ P.carrier.obj U := Iff.rfl

/-- Fixed membership at all tests determines the predicate. -/
theorem predicate_ext {P Q : SheafPredicate F}
    (h : ∀ U (x : F.val.obj U), x ∈ P.carrier.obj U ↔ x ∈ Q.carrier.obj U) : P = Q := by
  have he : P.carrier = Q.carrier := by
    ext U x
    exact h U x
  cases P
  cases Q
  cases he
  rfl

/-- Simplify `assemble (read P)` to the original subsheaf predicate `P`. -/
@[simp] theorem assemble_read (P : SheafPredicate F) : assemble (read P) = P :=
  predicate_ext fun _ _ => Iff.rfl

/-- Simplify `read (assemble d)` to the original membership table `d`. -/
@[simp] theorem read_assemble (d : Subtable F) : read (assemble d) = d :=
  Subtype.ext (Tables.ext fun _ => rfl)

/-- Theorem 22.2a for all relation subsheaves and partial domains. -/
def equiv (F : Sheaf J (Type u)) : Subtable F ≃ SheafPredicate F :=
  ⟨assemble, read, read_assemble, assemble_read⟩

end Subtable

end SHIGURE.Reconstruction.SheafTables
