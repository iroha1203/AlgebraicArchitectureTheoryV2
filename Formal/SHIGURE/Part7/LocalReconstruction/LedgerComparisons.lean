import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialComparisons
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerLinearCandidates

/-! # All invertible split-state comparisons

## Implementation notes

We keep the actual comparison graphs in both directions on every algebra.
The inverse equations are checked by relational composition. A generic
linear graph has a matrix by the correspondence of Theorem 22.2a(3).
This identifies the allowable state isomorphisms with all units of the
matrix algebra, then cuts out the three graph commutation equations of
Example 8.7. The fixed external roles and the atomic state are addressed
in the whole-diagram comparison.
-/

universe u

namespace SHIGURE.Reconstruction.SplitLedger

open Polynomial SemanticChanges SemanticChanges.CompletionCandidates
  ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

/-- A split coordinate in the same universe as the coefficient ring. -/
abbrev Coord := ULift.{u} (Fin 2)

/-- All graph isomorphisms of the split state, retaining an actual inverse graph. -/
structure StateIso (R : Type u) [CommRing R] where
  /-- The full natural linear comparison graph. -/
  hom : LinearGraph R Coord Coord
  /-- The inverse comparison on the same carriers. -/
  inv : LinearGraph R Coord Coord
  /-- One relational composite is the state diagonal. -/
  hom_inv : hom.comp inv = LinearGraph.identity R Coord
  /-- The other relational composite is the state diagonal. -/
  inv_hom : inv.comp hom = LinearGraph.identity R Coord

variable {R : Type u} [CommRing R]

/-- Graphs must commute with each of the original three independent families. -/
def Commutes (D E : LedgerRawData R) (f : LinearGraph R Coord Coord) : Prop :=
  f.comp (LinearGraph.read E.p) = LinearGraph.read D.p ∧
    (LinearGraph.read D.i).comp f = LinearGraph.read E.i ∧
    (LinearGraph.read D.j).comp f = LinearGraph.read E.j

/-- The graph comparisons between any two independent ledger presentations. -/
abbrev Compare (D E : LedgerRawData R) := {g : StateIso R // Commutes D E g.hom}

/-- A split-state graph acts on the unlifted carriers used by the ledger models. -/
def act (f : LinearGraph R Coord Coord) (S : Type u) [CommRing S] [Algebra R S]
    (x : Fin 2 → S) : Fin 2 → S :=
  fun j => f.graph.app S (fun k => x k.down) ⟨j⟩

/-- A triangle of linear graph tables commutes exactly when it commutes
on every input in every test algebra. -/
theorem comp_iff {ι κ τ : Type u} (f : LinearGraph R ι κ) (g : LinearGraph R κ τ)
    (h : LinearGraph R ι τ) :
    f.comp g = h ↔ ∀ (A : CommAlgCat.{u} R) (x : ι → A),
      g.graph.app A (f.graph.app A x) = h.graph.app A x := by
  constructor
  · intro e A x
    exact (Graph.app_comp f.graph g.graph A x).symm.trans
      (congrArg (fun F : LinearGraph R ι τ => F.graph.app A x) e)
  · intro e
    exact LinearGraph.ext (Graph.ext fun A x =>
      (Graph.app_comp f.graph g.graph A x).trans (e A x))

/-- A relational inverse on the split state is detected on the original
input tuple of every scalar extension. -/
theorem inverse_iff (f g : LinearGraph R Coord Coord) :
    f.comp g = LinearGraph.identity R Coord ↔
      ∀ (A : CommAlgCat.{u} R) (x : Coord → A), g.graph.app A (f.graph.app A x) = x := by
  rw [comp_iff]
  constructor
  · intro h A x
    exact (h A x).trans (Graph.app_identity (R := R) A x)
  · intro h A x
    exact (h A x).trans (Graph.app_identity (R := R) A x).symm

/-- A coordinate exchange is a genuine example of an invertible graph. -/
def swap (R : Type u) [CommRing R] : StateIso R := by
  let F : NaturalLinearMap R Coord Coord :=
    { app := fun S _ _ => LinearMap.pi fun j : Coord =>
        LinearMap.proj (R := S) (φ := fun _ => S) ⟨j.down.rev⟩
      naturality := fun _ _ _ => rfl }
  have h : (LinearGraph.read F).comp (LinearGraph.read F) = LinearGraph.identity R Coord := by
    apply (inverse_iff _ _).mpr
    intro A x
    simp only [LinearGraph.app_read]
    funext j
    exact congrArg (fun k => x ⟨k⟩) (Fin.rev_rev j.down)
  exact ⟨_, _, h, h⟩

/-- Over the integers the exchanged state is retained and the unchanged one is excluded. -/
theorem swap_slots :
    act (swap ℤ).hom ℤ ![1, 0] = ![0, 1] ∧ act (swap ℤ).hom ℤ ![1, 0] ≠ ![1, 0] := by
  have h : act (swap ℤ).hom ℤ ![1, 0] = ![0, 1] := by
    funext j
    rw [act, swap, LinearGraph.app_read]
    fin_cases j <;> rfl
  exact ⟨h, fun e => zero_ne_one (congrFun (h.symm.trans e) 0)⟩

/-- The literal preservation test on the independent readout and both operations.
Here the scalar input, the public value and the single-ledger state are fixed. -/
def Preserves (D E : LedgerRawData R) (f : LinearGraph R Coord Coord) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (v : Fin 2 → A),
    E.read A (act f A v) = D.read A v ∧
      ∀ (op : CopyingLedgerExamples.OperationName.{u}) (a : A),
        act f A (D.step A op v a) = E.step A op (act f A v) a

/-- The public graph equation expresses agreement of the readouts at every state. -/
private theorem p_iff (D E : LedgerRawData R) (f : LinearGraph R Coord Coord) :
    f.comp (LinearGraph.read E.p) = LinearGraph.read D.p ↔
      ∀ (A : CommAlgCat.{u} R) (v : Fin 2 → A), E.read A (act f A v) = D.read A v := by
  rw [comp_iff]
  simp only [LinearGraph.app_read]
  constructor
  · intro h A v
    exact congrFun (h A (fun i => v i.down)) ⟨0⟩
  · intro h A x
    funext j
    rw [Subsingleton.elim j ⟨0⟩]
    exact h A (fun i => x ⟨i⟩)

/-- The graph of an increment commutes exactly when all scalar tests commute. -/
private theorem direction_iff (d e : NaturalLinearMap R (ULift.{u} (Fin 1)) Coord)
    (f : LinearGraph R Coord Coord) :
    (LinearGraph.read d).comp f = LinearGraph.read e ↔
      ∀ (A : CommAlgCat.{u} R) (a : A),
        act f A (fun j => d.app A (fun _ => a) ⟨j⟩) = (fun j => e.app A (fun _ => a) ⟨j⟩) := by
  rw [comp_iff]
  simp only [LinearGraph.app_read]
  constructor
  · intro h A a
    exact funext fun i => congrFun (h A (fun _ => a)) ⟨i⟩
  · intro h A x
    have e : x = (fun _ => x ⟨0⟩) := funext fun j => congrArg x (Subsingleton.elim j ⟨0⟩)
    rw [e]
    exact funext fun j => congrFun (h A (x ⟨0⟩)) j.down

/-- The graph action preserves addition of two split states at the same test algebra. -/
private theorem act_add (f : LinearGraph R Coord Coord) (A : CommAlgCat.{u} R)
    (v w : Fin 2 → A) : act f A (v + w) = act f A v + act f A w := by
  funext j
  exact congrFun (f.add A (fun k => v k.down) (fun k => w k.down)) ⟨j⟩

/-- Commutation with every original operation is equivalent to the three graph
equations: test each increment at zero, and use linearity at arbitrary states. -/
theorem commutes_steps (D E : LedgerRawData R) (f : LinearGraph R Coord Coord) :
    Commutes D E f ↔ Preserves D E f := by
  rw [Commutes, p_iff, direction_iff, direction_iff]
  constructor
  · rintro ⟨p, i, j⟩ A v
    refine ⟨p A v, ?_⟩
    intro op a
    cases op with
    | apply => exact (act_add f A v _).trans (congrArg (act f A v + ·) (i A a))
    | compact => exact (act_add f A v _).trans (congrArg (act f A v + ·) (j A a))
  · intro h
    refine ⟨fun A v => (h A v).1, ?_, ?_⟩
    · intro A a
      exact add_left_cancel ((act_add f A 0 _).symm.trans ((h A 0).2 .apply a))
    · intro A a
      exact add_left_cancel ((act_add f A 0 _).symm.trans ((h A 0).2 .compact a))


section Matrices

variable {ι κ τ : Type u} [Fintype ι] [DecidableEq ι]

/-- Read a comparison's whole matrix using the same basis as the ledger maps. -/
abbrev matrix (F : LinearGraph R ι κ) : Matrix κ ι R := extractMatrix F.natural

/-- Equality of matrices detects equality on every singleton graph test. -/
theorem matrix_injective : Function.Injective (matrix (R := R) (ι := ι) (κ := κ)) :=
  (LinearGraph.matrices (R := R) (ι := ι) (κ := κ)).symm.injective

/-- The relational diagonal gives the identity matrix. -/
theorem matrix_id : matrix (LinearGraph.identity R ι) = 1 := by
  have e : (LinearGraph.identity R ι).natural.app R = LinearMap.id :=
    LinearMap.ext (Graph.app_identity (R := R) R)
  change LinearMap.toMatrix' ((LinearGraph.identity R ι).natural.app R) = _
  rw [e, LinearMap.toMatrix'_id]

/-- The order of factors is the one induced by relational composition. -/
theorem matrix_comp [Fintype κ] [DecidableEq κ]
    (F : LinearGraph R ι κ) (G : LinearGraph R κ τ) :
    matrix (F.comp G) = matrix G * matrix F := by
  have e : (F.comp G).natural.app R = (G.natural.app R).comp (F.natural.app R) :=
    LinearMap.ext (Graph.app_comp F.graph G.graph R)
  change LinearMap.toMatrix' ((F.comp G).natural.app R) = _
  rw [e]
  exact LinearMap.toMatrix'_comp _ _

/-- Commutation can be tested in matrices for every pair of ranks. -/
theorem matrix_eq_iff (F G : LinearGraph R ι κ) : F = G ↔ matrix F = matrix G :=
  matrix_injective.eq_iff.symm

end Matrices

/-- All invertible two-by-two matrices over the coefficient ring. -/
abbrev GL (R : Type u) [CommRing R] := (Matrix Coord Coord R)ˣ

namespace StateIso

/-- Extract both matrices. The relational inverse equations prove invertibility. -/
def unit (g : StateIso R) : GL R where
  val := matrix g.hom
  inv := matrix g.inv
  val_inv := by rw [← matrix_comp, g.inv_hom, matrix_id]
  inv_val := by rw [← matrix_comp, g.hom_inv, matrix_id]

/-- Each invertible matrix induces forward and inverse graphs on all algebras. -/
def ofUnit (g : GL R) : StateIso R where
  hom := LinearGraph.matrices g.val
  inv := LinearGraph.matrices g.inv
  hom_inv := by
    apply matrix_injective
    rw [matrix_comp, matrix_id]
    exact (congrArg₂ (· * ·) (LinearGraph.matrices.symm_apply_apply g.inv)
      (LinearGraph.matrices.symm_apply_apply g.val)).trans g.inv_val
  inv_hom := by
    apply matrix_injective
    rw [matrix_comp, matrix_id]
    exact (congrArg₂ (· * ·) (LinearGraph.matrices.symm_apply_apply g.val)
      (LinearGraph.matrices.symm_apply_apply g.inv)).trans g.val_inv

/-- Equality of both original graph tables implies equality of isomorphisms. -/
private theorem tables {g h : StateIso R} (a : g.hom = h.hom) (b : g.inv = h.inv) : g = h := by
  cases g
  cases h
  cases a
  cases b
  rfl

/-- The comparison matrix bijection, with no field or determinant choice. -/
def equiv : StateIso R ≃ GL R where
  toFun := unit
  invFun := ofUnit
  left_inv g := tables (LinearGraph.matrices.apply_symm_apply g.hom)
    (LinearGraph.matrices.apply_symm_apply g.inv)
  right_inv g := Units.ext (LinearGraph.matrices.symm_apply_apply g.val)

/-- The forward graph determines the inverse, even on nonfree test algebras. -/
@[ext] theorem ext {g h : StateIso R} (a : g.hom = h.hom) : g = h :=
  equiv.injective (Units.ext (congrArg matrix a))

end StateIso

/-- The three commuting squares in coordinates. The single ledger and the
parameter are fixed, so each matrix refers to the split state. -/
def Intertwines (D E : LedgerRawData R) (g : GL R) : Prop :=
  extractMatrix E.p * g.val = extractMatrix D.p ∧
    g.val * extractMatrix D.i = extractMatrix E.i ∧
    g.val * extractMatrix D.j = extractMatrix E.j

/-- For the identity matrix, intertwining is equality of all three natural
families by uniqueness of their matrices. -/
theorem intertwines_one (D E : LedgerRawData R) : Intertwines D E 1 ↔ D = E := by
  constructor
  · intro h
    simp only [Intertwines, Units.val_one, Matrix.mul_one, Matrix.one_mul] at h
    apply LedgerRawData.ext
    · exact matrixEquiv.symm.injective h.1.symm
    · exact matrixEquiv.symm.injective h.2.1
    · exact matrixEquiv.symm.injective h.2.2
  · rintro rfl
    simp [Intertwines]

/-- All invertible matrices satisfying the original equations. -/
abbrev Intertwiners (D E : LedgerRawData R) := {g : GL R // Intertwines D E g}

/-- Reading matrices turns the three original graph conditions into exactly the
matrix equations, including both directions when some parameters vanish. -/
theorem commutes_iff (D E : LedgerRawData R) (g : StateIso R) :
    Commutes D E g.hom ↔ Intertwines D E g.unit := by
  unfold Commutes Intertwines
  rw [matrix_eq_iff, matrix_eq_iff ((LinearGraph.read D.i).comp g.hom),
    matrix_eq_iff ((LinearGraph.read D.j).comp g.hom)]
  rw [matrix_comp, matrix_comp, matrix_comp]
  simp only [matrix, LinearGraph.natural_read]
  rfl

/-- Example 22.6(1) on each hom. Every admissible invertible matrix occurs,
and no other comparison does. -/
def comparisons (D E : LedgerRawData R) : Compare D E ≃ Intertwiners D E :=
  StateIso.equiv.subtypeEquiv (commutes_iff D E)

end

end SHIGURE.Reconstruction.SplitLedger
