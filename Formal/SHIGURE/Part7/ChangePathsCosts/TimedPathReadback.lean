import Formal.SHIGURE.Part3.ConstrainedChanges.GeneralChangePaths

/-! # Exact object readback for finite timed paths (Theorem E.6)

## Implementation notes

Section 8.4 retains intermediate vertex models and their identifications with both
incident rules. We keep those choices as separate finite variables, including the
two incidences at each interior time. Thus the inverse reconstructs the actual
object of the categorical pullback. The time positions of external identifications
can repeat, in particular at length zero. Restrictions on names apply only to the
specified vertices and rule witnesses, with no change to the ambient category.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

universe c ch e eh j

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} (F : E ⥤ ChangeGroupoid C) (n : ℕ)
    (pos : J → Fin (n + 1)) (fixed : J → C)

/-- The incidence and external isomorphisms at fixed choices of states and witnessed rules. -/
abbrev Identifications (v : Fin (n + 1) → C) (r : Fin n → E) :=
  (∀ i : Fin n, v i.castSucc ≅ (F.obj (r i)).of.left) ×
  (∀ i : Fin n, (F.obj (r i)).of.right ≅ v i.succ) ×
  (∀ k, v (pos k) ≅ fixed k)

/-- A dependent tuple of the primitive path variables before any path conditions. -/
abbrev Rows :=
  Σ v : Fin (n + 1) → C, Σ r : Fin n → E, Identifications F n pos fixed v r

section Inverse

variable {F n pos fixed}

/-- Read out the entire tuple of times, rule witnesses and specified isomorphisms. -/
def read (x : GeneralFixedPath F n pos fixed) : Rows F n pos fixed :=
  ⟨fun i => (x.fst.vertex i).of, x.fst.edge, x.fst.sourceIso, x.fst.targetIso,
    generalFixedIdentification x⟩

/-- Assemble a tuple in the actual fixed path groupoid of §8.4. -/
def assemble (z : Rows F n pos fixed) : GeneralFixedPath F n pos fixed :=
  generalFixedPathObj F n pos fixed
    { vertex := fun i => ⟨z.1 i⟩
      edge := z.2.1
      sourceIso := z.2.2.1
      targetIso := z.2.2.2.1 }
    z.2.2.2.2

/-- Assembly preserves every component, including distinct identifications at equal times. -/
theorem read_assemble (z : Rows F n pos fixed) : read (assemble z) = z := rfl

/-- Theorem E.6. Reassembling the read entries recovers the original pullback object. -/
theorem assemble_read (x : GeneralFixedPath F n pos fixed) : assemble (read x) = x := by
  rcases x with ⟨p, ⟨⟨⟩⟩, α⟩
  apply congrArg (fun z => endpointFiberObj (generalVertexEvaluation F n pos)
    ⟨Discrete.functor fixed⟩ p z)
  apply Iso.ext
  apply Core.hom_ext
  exact NatTrans.ext (funext fun _ => rfl)

end Inverse

/-- Strict round trips between complete timed tuples and objects of the iterated
two-fiber product with the given fixed identifications. -/
def rowsEquiv : Rows F n pos fixed ≃ GeneralFixedPath F n pos fixed :=
  ⟨assemble, read, read_assemble, assemble_read⟩

variable (S : C → Prop) (H : E → Prop)

/-- The names allowed at vertices and at steps restrict the objects of §8.4. -/
abbrev Named :=
  {x : GeneralFixedPath F n pos fixed //
    (∀ i, S (x.fst.vertex i).of) ∧ ∀ i, H (x.fst.edge i)}

/-- All time-indexed choices from the specified carriers and records, without any
assumption that those carriers represent objects outside the named family. -/
abbrev NamedRows :=
  Σ v : Fin (n + 1) → {a // S a}, Σ r : Fin n → {b // H b},
    Identifications F n pos fixed (fun i => (v i).val) (fun i => (r i).val)

section NamedInverse

variable {F n pos fixed S H}

/-- Reading a named path preserves the original carrier and witness at every index. -/
def namedRead (x : Named F n pos fixed S H) : NamedRows F n pos fixed S H :=
  ⟨fun i => ⟨(x.val.fst.vertex i).of, x.property.1 i⟩,
    fun i => ⟨x.val.fst.edge i, x.property.2 i⟩,
    x.val.fst.sourceIso, x.val.fst.targetIso, generalFixedIdentification x.val⟩

/-- Assemble the actual path and retain the membership of its vertex and rule records. -/
def namedAssemble (z : NamedRows F n pos fixed S H) : Named F n pos fixed S H :=
  ⟨assemble ⟨fun i => (z.1 i).val, fun i => (z.2.1 i).val, z.2.2⟩,
    fun i => (z.1 i).property, fun i => (z.2.1 i).property⟩

/-- No label or endpoint identification is lost when a named tuple is assembled. -/
theorem namedRead_assemble (z : NamedRows F n pos fixed S H) :
    namedRead (namedAssemble z) = z := rfl

/-- Every named path occurs in the tuple representation with its original choices. -/
theorem namedAssemble_read (x : Named F n pos fixed S H) :
    namedAssemble (namedRead x) = x :=
  Subtype.ext (assemble_read x.val)

end NamedInverse

/-- Theorem E.6. The named tuple enumeration can be used directly on the corresponding
objects in the ambient path groupoid, at zero and positive lengths. -/
def namedEquiv : NamedRows F n pos fixed S H ≃ Named F n pos fixed S H :=
  ⟨namedAssemble, namedRead, namedRead_assemble, namedAssemble_read⟩

end SHIGURE.TimedPaths
