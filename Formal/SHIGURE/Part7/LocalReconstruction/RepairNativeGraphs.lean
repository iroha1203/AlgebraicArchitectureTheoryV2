import Formal.SHIGURE.Part7.LocalReconstruction.RepairNativeMaps
import Formal.SHIGURE.Part7.LocalReconstruction.RepairScopeInclusion

/-! # Native graph readings of regular repairs in Theorem 22.5

## Implementation notes

Proposition 11.5a supplies the regular targets and their actual comparison
isomorphisms. First compare the full graph of each symbol with the primitive
table of Theorem 22.2. Evaluating only at zero would miss the equivariance
tests on other inputs. The two directions of the same isomorphism then give
the two signs of the vertex coordinate in (22.7). Permission enlargement
keeps the carriers fixed, so the native readings can be compared directly.
-/

noncomputable section

universe u v w t i j m n s r l o d

namespace SHIGURE.Reconstruction.RepairRule.Native

open CategoryTheory Quiver Ariadne ActionRule

attribute [local instance] ActionRule.output

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

/-- Theorem 22.2 reads every unary symbol of an active model on its original carriers. -/
theorem symbol_graph (M : ActionRule.Models H) (a : Symbol H)
    (b : M.carrier a.source) (z : M.carrier a.target) :
    ((reading H).obj M).tables.graph (.total a) (assign H M.toActionData b) ⟨z⟩ ↔
      execute M.toActionData a b = z := by
  change (Primitive.read (model H M).obj).graph _ _ _ ↔ _
  rw [Primitive.graph_read, Structure.graph_total_iff]
  exact ⟨fun h => congrArg ULift.down h, fun h => ULift.ext _ _ h⟩

/-- Assembling the local symbol graph computes the original action or edge on every input. -/
theorem symbol_apply (M : ActionRule.Models H) (a : Symbol H) (b : M.carrier a.source) :
    (((reading H).obj M).assemble.obj.total a (assign H M.toActionData b)).down =
      execute M.toActionData a b := by
  have h := (symbol_graph M a b _).mpr rfl
  rw [Primitive.graph_assemble _ ((reading H).obj M).valid, Structure.graph_total_iff] at h
  exact congrArg ULift.down h

/-- The named edge slots in the two readings of Proposition 11.5a agree on every pair. -/
theorem step_graph (A : Table H L S J) (e : Edge V) (b : R.A e.1) (z : R.A e.2.1) :
    ((reading H).obj A.valid.target).tables.graph (.total (.step e))
      (assign H A.valid.target.toActionData b) ⟨z⟩ ↔ A.ops.graph e b z :=
  (symbol_graph A.valid.target (.step e) b z).trans (A.ops.graph_iff e b z).symm

/-- The inverse formula of Theorem 22.5 recovers every edge test from its correction. -/
theorem step_graph_affine (A : Table H L S J) (e : Edge V) (b : R.A e.1) (z : R.A e.2.1) :
    ((reading H).obj A.valid.target).tables.graph (.total (.step e))
      (assign H A.valid.target.toActionData b) ⟨z⟩ ↔
      R.edgeRho e b + A.valid.solution.h.val e = z := by
  rw [step_graph, MapTable.graph_iff, A.operation]
  rfl

/-- At the source origin the native edge graph singles out the coordinate of (22.7). -/
theorem step_graph_zero (A : Table H L S J) (e : Edge V) (z : R.A e.2.1) :
    ((reading H).obj A.valid.target).tables.graph (.total (.step e))
      (assign H A.valid.target.toActionData (0 : R.A e.1)) ⟨z⟩ ↔
      A.valid.solution.h.val e = z := by
  rw [step_graph_affine, map_zero, zero_add]

/-- The edge coordinate of (22.7) computed by actual local assembly at zero. -/
theorem step_zero (A : Table H L S J) (e : Edge V) :
    (((reading H).obj A.valid.target).assemble.obj.total (.step e)
      (assign H A.valid.target.toActionData (0 : R.A e.1))).down = A.valid.solution.h.val e :=
  symbol_apply A.valid.target (.step e) (0 : R.A e.1)

/-- On the fixed subdiagram the edge test of Proposition 11.5a uses the reference transport. -/
theorem step_graph_pinned (A : Table H L S J) (e : Edge V) (he : e ∈ L.P.edges)
    (b : R.A e.1) (z : R.A e.2.1) :
    ((reading H).obj A.valid.target).tables.graph (.total (.step e))
      (assign H A.valid.target.toActionData b) ⟨z⟩ ↔ R.edgeRho e b = z := by
  rw [step_graph, MapTable.graph_iff, A.valid.pinned.1 e he]

/-- On each forbidden candidate the whole graph is the one prescribed by the rule. -/
theorem step_graph_forbidden (A : Table H L S J) (e : L.Candidate) (he : e ∉ S)
    (b : R.A e.val.1) (z : R.A e.val.2.1) :
    ((reading H).obj A.valid.target).tables.graph (.total (.step e.val))
      (assign H A.valid.target.toActionData b) ⟨z⟩ ↔ R.edgeRho e.val b = z := by
  rw [step_graph, MapTable.graph_iff, A.valid.pinned.2 e he]

/-- The external element in Proposition 11.5a acts by the given regular action. -/
theorem shift_graph (A : Table H L S J) (x : V) (g b z : R.A x) :
    ((reading H).obj A.valid.target).tables.graph (.total (.shift x g))
      (assign H A.valid.target.toActionData b) ⟨z⟩ ↔ g + b = z :=
  symbol_graph A.valid.target (.shift x g) b z

/-- A native action slot at zero recovers its external parameter without any edge input. -/
theorem shift_graph_zero (A : Table H L S J) (x : V) (g z : R.A x) :
    ((reading H).obj A.valid.target).tables.graph (.total (.shift x g))
      (assign H A.valid.target.toActionData (0 : R.A x)) ⟨z⟩ ↔ g = z := by
  rw [shift_graph, add_zero]

/-- Assembly recovers the element naming an external action by acting on the origin. -/
theorem shift_zero (A : Table H L S J) (x : V) (g : R.A x) :
    (((reading H).obj A.valid.target).assemble.obj.total (.shift x g)
      (assign H A.valid.target.toActionData (0 : R.A x))).down = g :=
  (symbol_apply A.valid.target (.shift x g) (0 : R.A x)).trans (add_zero g)

variable (c : W ≃ (∀ i, J i)) {A B : Table H L S J}

/-- The forward graph of the actual target isomorphism retains the entire comparison. -/
theorem hom_graph (f : A ⟶ B) (x : V) (b z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ f.graph.graph x b z :=
  (map_entry H (targetIso (Table.homEquiv c A B f)).hom x b z).trans
    (f.graph.graph_iff x b z).symm

/-- The reverse native graph agrees on every pair with the inverse table in Theorem 22.5. -/
theorem inv_graph (f : A ⟶ B) (x : V) (b z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).inv.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ (Groupoid.inv f).graph.graph x b z := by
  rw [(Groupoid.inv f).graph.graph_iff, Table.inv_apply]
  exact map_entry H (targetIso (Table.homEquiv c A B f)).inv x b z

/-- The vertex parameter of (22.7) reconstructs the forward comparison at every input. -/
theorem hom_graph_translation (f : A ⟶ B) (x : V) (b z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b + (Table.solutionHomEquiv A B f).b.val x = z := by
  rw [hom_graph, MapTable.graph_iff, Table.Hom.translation, Table.solutionHom_zero]

/-- The same parameter reconstructs the inverse by subtraction at every input. -/
theorem inv_graph_translation (f : A ⟶ B) (x : V) (b z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).inv.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b - (Table.solutionHomEquiv A B f).b.val x = z := by
  rw [inv_graph, MapTable.graph_iff, Table.inv_apply, Table.solutionHom_zero]

/-- Proposition 11.5a reads the forward coordinate of (22.7) at the fixed origin of a sort. -/
theorem hom_graph_zero (f : A ⟶ B) (x : V) (z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table.graph
      (sort H x) ⟨(0 : R.A x)⟩ ⟨z⟩ ↔ (Table.solutionHomEquiv A B f).b.val x = z := by
  rw [hom_graph_translation, zero_add]

/-- Evaluation of the inverse at the same origin gives the negative coordinate. -/
theorem inv_graph_zero (f : A ⟶ B) (x : V) (z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).inv.table.graph
      (sort H x) ⟨(0 : R.A x)⟩ ⟨z⟩ ↔ -(Table.solutionHomEquiv A B f).b.val x = z := by
  rw [inv_graph_translation, zero_sub]

/-- Evaluating the forward local map at zero extracts the actual translation of (22.7). -/
theorem hom_zero (f : A ⟶ B) (x : V) :
    (((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table.apply
      (sort H x) ⟨(0 : R.A x)⟩).down = (Table.solutionHomEquiv A B f).b.val x := by
  have h := (hom_graph_zero c f x _).mpr rfl
  rw [MapTable.graph_iff] at h
  exact congrArg ULift.down h

/-- Evaluating the reverse local map at zero extracts the opposite translation. -/
theorem inv_zero (f : A ⟶ B) (x : V) :
    (((reading H).mapIso (targetIso (Table.homEquiv c A B f))).inv.table.apply
      (sort H x) ⟨(0 : R.A x)⟩).down = -(Table.solutionHomEquiv A B f).b.val x := by
  have h := (inv_graph_zero c f x _).mpr rfl
  rw [MapTable.graph_iff] at h
  exact congrArg ULift.down h

/-- The fixed-origin test of Proposition 11.5a forces the full identity graph there. -/
theorem hom_graph_pinned (f : A ⟶ B) (x : V) (hx : x ∈ L.P.vertices) (b z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b = z := by
  rw [hom_graph_translation, Table.solutionHom_zero, f.pointed x hx, add_zero]

/-- The inverse also acts identically at every input of a fixed sort. -/
theorem inv_graph_pinned (f : A ⟶ B) (x : V) (hx : x ∈ L.P.vertices) (b z : R.A x) :
    ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).inv.table.graph
      (sort H x) ⟨b⟩ ⟨z⟩ ↔ b = z := by
  rw [inv_graph_translation, Table.solutionHom_zero, f.pointed x hx, sub_zero]

/-- The forbidden-edge square holds on full local graphs even when the endpoint
translations are nonzero. The middle value is the source comparison output. -/
theorem hom_graph_forbidden (f : A ⟶ B) (e : L.Candidate) (he : e ∉ S)
    (b : R.A e.val.1) (z : R.A e.val.2.1) :
    let g := ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table
    g.graph (sort H e.val.2.1) ⟨R.edgeRho e.val b⟩ ⟨z⟩ ↔
      ∃ y : R.A e.val.1, g.graph (sort H e.val.1) ⟨b⟩ ⟨y⟩ ∧ R.edgeRho e.val y = z := by
  intro g
  have hg (x : V) (u v : R.A x) : g.graph (sort H x) ⟨u⟩ ⟨v⟩ ↔ f.graph.apply x u = v :=
    (hom_graph c f x u v).trans (f.graph.graph_iff x u v)
  rw [hg, f.reference e he]
  constructor
  · exact fun h => ⟨_, (hg _ _ _).mpr rfl, h⟩
  · rintro ⟨y, hy, hz⟩
    rw [(hg _ _ _).mp hy, hz]

/-- Reading the inverse table gives the same forbidden-edge square in the other direction. -/
theorem inv_graph_forbidden (f : A ⟶ B) (e : L.Candidate) (he : e ∉ S)
    (b : R.A e.val.1) (z : R.A e.val.2.1) :
    let g := ((reading H).mapIso (targetIso (Table.homEquiv c A B f))).inv.table
    g.graph (sort H e.val.2.1) ⟨R.edgeRho e.val b⟩ ⟨z⟩ ↔
      ∃ y : R.A e.val.1, g.graph (sort H e.val.1) ⟨b⟩ ⟨y⟩ ∧ R.edgeRho e.val y = z := by
  have hi (x : V) (u v : R.A x) :=
    (inv_graph c f x u v).trans (hom_graph c (Groupoid.inv f) x u v).symm
  exact (hi _ _ _).trans ((hom_graph_forbidden c (Groupoid.inv f) e he b z).trans
    (exists_congr fun _ => and_congr (hi _ _ _).symm Iff.rfl))

/-- Equation (22.7) for the coordinates obtained entirely from the native readings
of Theorem 22.2. The differential on a forbidden edge follows from its two endpoint
records, independently of which presentation labels they carry. -/
theorem reading_translation_conditions (f : A ⟶ B) :
    let h : Table H L S J → R.C1 := fun M e =>
      (((reading H).obj M.valid.target).assemble.obj.total (.step e)
        (assign H M.valid.target.toActionData (0 : R.A e.1))).down
    let b : R.C0 := fun x =>
      (((reading H).mapIso (targetIso (Table.homEquiv c A B f))).hom.table.apply
        (sort H x) ⟨(0 : R.A x)⟩).down
    h B = h A + R.d0 b ∧ (∀ x ∈ L.P.vertices, b x = 0) ∧
      (∀ e : L.Candidate, e ∉ S → R.d0 b e.val = 0) := by
  intro h b
  have hh (M : Table H L S J) : h M = M.valid.solution.h.val := funext (step_zero M)
  have hb : b = f.raw.offset := funext (hom_zero c f)
  rw [hh A, hh B, hb]
  exact Table.translation_conditions f

/-- Enlarging permissions keeps the full native object of Theorem 22.2, including actions. -/
theorem enlarge_reading (i : S ⊆ T) (A : Table H L S J) :
    (reading H).obj ((Table.enlarge H J i).obj A).valid.target =
      (reading H).obj A.valid.target := rfl

/-- Theorem 22.5 keeps both native comparison graphs under every permission inclusion. -/
theorem enlarge_target_iso (i : S ⊆ T) (f : A ⟶ B) :
    (reading H).mapIso (targetIso (Table.homEquiv c _ _ ((Table.enlarge H J i).map f))) =
      (reading H).mapIso (targetIso (Table.homEquiv c A B f)) := rfl

end SHIGURE.Reconstruction.RepairRule.Native
