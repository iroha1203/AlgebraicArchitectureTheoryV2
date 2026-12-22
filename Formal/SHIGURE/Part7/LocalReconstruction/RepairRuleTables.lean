import Formal.SHIGURE.Part7.LocalReconstruction.FiniteTables
import Formal.SHIGURE.Part4.Ariadne.CarriedTest

/-! # Reading the regular action records in Theorem 22.5

## Implementation notes

The active carriers on a permitted output are the actual projection
kernels of Setting 11.1. A graph slot therefore names its edge, the
source element and the proposed target element. The empty source
model has no operation inputs. Its unique comparison and the singleton
evaluation are handled by Proposition 11.5a's conditional fiber.

Use the graph tables of Theorem 22.2 with the primitive equivariance,
face and support tests of Proposition 11.5a on the assembled operations.
These tests precede the passage to cochains. Merely collecting the
corrections at zero would presuppose equivariance. A separate family
of finite tables stores each vertex value of a change of presentation.
-/

namespace SHIGURE.Reconstruction.RepairRule

open CategoryTheory Quiver SHIGURE.Ariadne ActionData ActionRule

attribute [local instance] ActionRule.output

universe u v w t i j m n s r l o d

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {H : Frame K R}
  {L : Layout K} {S T : Set L.Candidate} {I : Type l} {J : I → Type o} {W : Type d}

/-- Every regular edge operation is read on all inputs, with its own source and target kernels. -/
abbrev EdgeTable (R : Selection p q X) :=
  MapTable (fun e : Edge V => R.A e.1) (fun e => R.A e.2.1)

/-- Theorem 22.5, primitive part of a permissible change of Proposition 11.5a.
The fields are finite graph readings, a family of parameter readings and the three
original tests on the primitive data. -/
structure Table (H : Frame K R) (L : Layout K) (S : Set L.Candidate)
    {I : Type l} (J : I → Type o) where
  /-- The named regular operations as compatible membership tables. -/
  ops : EdgeTable R
  /-- The presentation label, with all its primitive entries kept separately. -/
  tags : Tables J
  /-- Equivariance, every face law, and the fixed and forbidden edge tests. -/
  valid : Allowed H L S ops.apply

section Example

open ThreeExample

/-- Read the actual forbidden edge in the order-three example of Proposition 11.5a.
The original graph contains the zero response. The displayed one excludes it because
the target origin moved and the source origin stayed fixed. -/
theorem forbidden_graph :
    (MapTable.read (Carried.original changeAtTarget)).graph edge 0 0 ∧
    ¬ (MapTable.read (Carried.displayed changeAtTarget)).graph edge 0 0 := by
  constructor
  · exact ((Carried.allowed changeAtTarget).pinned.2 candidate (fun h => h) 0).trans
      (map_zero _)
  · intro h
    change Carried.displayed changeAtTarget edge 0 = 0 at h
    apply change_violates_old
    rw [Carried.displayed_edge, h, selection.act_zero, Category.comp_id]

/-- The same physical solution admits these two labels. Reading only the original edge
functions would lose a change of origin that is visible in the displayed comparison. -/
theorem distinct_records :
    MapTable.read (Carried.original unchanged) =
      MapTable.read (Carried.original changeAtTarget) ∧
    Tables.read (Carried.shift unchanged) ≠ Tables.read (Carried.shift changeAtTarget) := by
  refine ⟨rfl, fun h => ?_⟩
  have he : (0 : selection.C0) = Carried.shift changeAtTarget := congrArg Tables.value h
  have hd := Carried.forbidden changeAtTarget candidate (fun h => h)
  rw [← he, map_zero] at hd
  exact forbidden_graph.2 hd

end Example

/-- The transport table of Setting 11.1 records exactly the unique actual factorization. -/
theorem transport_graph (R : Selection p q X) (e : Edge V) (b : R.A e.1) (c : R.A e.2.1) :
    (MapTable.read (fun d a => R.edgeRho d a) : EdgeTable R).graph e b c ↔
      R.path e.2.2.toPath ≫ R.act c = R.act b ≫ R.path e.2.2.toPath := by
  change R.rho e.2.2.toPath b = c ↔ _
  exact ⟨fun h => h ▸ R.rho_spec e.2.2.toPath b, fun h => (R.rho_unique _ _ h).symm⟩

/-- The face value in the finite readings is determined by the actual comparison in the tower. -/
theorem defect_reading (H : Frame K R) (f : K.F) (a : R.A (K.tgt f)) :
    (Tables.read H.delta).value f = a ↔
      R.path (K.left f) ≫ arrow (H.compare f) = R.path (K.right f) ≫ R.act a :=
  ⟨fun e => (show H.delta f = a from e) ▸ H.delta_spec f,
    fun h => (H.delta_unique f a h).symm⟩

namespace Table

/-- Equality of the finite operation tables and of every retained label is sufficient. -/
@[ext] theorem ext {A B : Table H L S J} (ho : A.ops = B.ops) (ht : A.tags = B.tags) :
    A = B := by
  cases A
  cases B
  cases ho
  cases ht
  rfl

/-- The input test on raw finite tables consists solely of primitive tests on the named
operations. It includes each face equation at every element of its source kernel. -/
theorem test_iff (H : Frame K R) (L : Layout K) (S : Set L.Candidate)
    (g : EdgeTable R) (t : Tables J) :
    (∃ A : Table H L S J, A.ops = g ∧ A.tags = t) ↔
      (∀ (e : Edge V) (b x : R.A e.1), g.apply e (b + x) = R.edgeRho e b + g.apply e x) ∧
      (∀ f : K.F, ∀ x, H.delta f + ActiveOps.run g.apply (K.left f) x =
        ActiveOps.run g.apply (K.right f) x) ∧
      (∀ e ∈ L.P.edges, ∀ b, g.apply e b = R.edgeRho e b) ∧
      (∀ e : L.Candidate, e ∉ S → ∀ b, g.apply e.val b = R.edgeRho e.val b) := by
  constructor
  · rintro ⟨A, rfl, rfl⟩
    exact ⟨A.valid.equivariant, A.valid.laws, A.valid.pinned⟩
  · rintro ⟨he, hl, hp⟩
    exact ⟨⟨g, t, he, hl, hp⟩, rfl, rfl⟩

variable (c : W ≃ (∀ i, J i))

/-- Read each slot of an actual admissible record. The label chart separates the components
of the vertex shift when the presentation uses the full space of vertex cochains. -/
def read (A : Adm H L S W) : Table H L S J where
  ops := MapTable.read A.obj.op
  tags := Tables.read (c A.obj.label)
  valid := by
    have he : (MapTable.read A.obj.op : EdgeTable R).apply = A.obj.op :=
      by funext i a; rw [MapTable.apply_read]
    rw [he]
    exact accepted A

/-- Assemble a record directly from the graph slots. No expression for a solved correction
or choice of a representative of a repair class is required. -/
noncomputable def assemble (A : Table H L S J) : Adm H L S W :=
  ⟨⟨A.ops.apply, c.symm A.tags.value⟩, A.valid⟩

/-- Evaluation of an assembled operation is precisely the singleton graph test. -/
theorem assemble_graph (A : Table H L S J) (e : Edge V) (b : R.A e.1) (z : R.A e.2.1) :
    A.ops.graph e b z ↔ (assemble c A).obj.op e b = z :=
  A.ops.graph_iff e b z

/-- Reading after assembly recovers all finite pieces of the graphs and every label.
Simplification cancels this adjacent pair and leaves the input table. -/
@[simp] theorem read_assemble (A : Table H L S J) : read c (assemble c A) = A := by
  refine ext (MapTable.read_apply A.ops) ?_
  change Tables.read (c (c.symm A.tags.value)) = A.tags
  rw [c.apply_symm_apply, Tables.read_value]

/-- Assembly after reading returns the actual tested record, including its label.
Simplification cancels this adjacent pair and leaves the input record. -/
@[simp] theorem assemble_read (A : Adm H L S W) : assemble c (read c A) = A := by
  rcases A with ⟨⟨op, w⟩, h⟩
  apply ObjectProperty.FullSubcategory.ext
  have he : (MapTable.read op : EdgeTable R).apply = op :=
    by funext i a; rw [MapTable.apply_read]
  change (⟨(MapTable.read op : EdgeTable R).apply, c.symm (c w)⟩ : Record H L S W) =
    ⟨op, w⟩
  rw [he, c.symm_apply_apply]

/-- Object recovery in Theorem 22.5 at every chosen scope, before forgetting any labels. -/
noncomputable def objectEquiv (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Adm H L S W ≃ Table H L S J where
  toFun := read c
  invFun := assemble c
  left_inv := assemble_read c
  right_inv := read_assemble c

/-- Evaluation at zero gives every allowed correction, with a separate presentation label.
The inverse recovers all values, including those away from zero. -/
noncomputable def solutionEquiv (H : Frame K R) (L : Layout K) (S : Set L.Candidate)
    (J : I → Type o) : Table H L S J ≃ Solution H L S × Tables J where
  toFun A := (A.valid.solution, A.tags)
  invFun x := {
    ops := MapTable.read (affine R x.1.h.val)
    tags := x.2
    valid := by
      have he : (MapTable.read (affine R x.1.h.val) : EdgeTable R).apply =
          affine R x.1.h.val := by funext i a; rw [MapTable.apply_read]
      rw [he]
      exact allowed_affine x.1
  }
  left_inv A := by
    refine ext ?_ rfl
    change MapTable.read (affine R A.valid.solution.h.val) = A.ops
    rw [A.valid.restore, MapTable.read_apply]
  right_inv x := by
    refine Prod.ext (Solution.ext (Subtype.ext ?_)) rfl
    funext e
    change (MapTable.read (affine R x.1.h.val) : EdgeTable R).apply e 0 = x.1.h.val e
    rw [MapTable.apply_read]
    exact congrFun (read_affine R x.1.h.val) e

/-- Every accepted graph on all inputs is exactly the affine function obtained from zero. -/
theorem operation (A : Table H L S J) (e : Edge V) (x : R.A e.1) :
    A.ops.apply e x = R.edgeRho e x + A.ops.apply e 0 :=
  (regular_equivariant_iff R _).mp A.valid.equivariant e x

end Table

end SHIGURE.Reconstruction.RepairRule
