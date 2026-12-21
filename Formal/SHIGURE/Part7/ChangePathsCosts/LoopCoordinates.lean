import Formal.SHIGURE.Part7.ChangePathsCosts.LoopAction
import Formal.SHIGURE.Part4.Ariadne.FreezeFieldClass
import Mathlib.LinearAlgebra.Pi

/-! # The actual cochain spaces and differentials of Example E.2

## Implementation notes

We evaluate the cochains of Chapter 11 on the only vertex and the only
edge after showing that the original support predicates are unrestricted.
Using an unrelated complex of copies of the field would lose the map to
the class of the original repair problem.
-/

noncomputable section
universe u

namespace SHIGURE.LoopCohomology

open CategoryTheory SHIGURE.Ariadne SHIGURE.AdmissiblePathsCosts SHIGURE.SemanticChanges
open SHIGURE.Ariadne.AffineTower

variable (k : Type u) [Field k]

/-- The degree-zero subspace in the field complex of Example E.2. -/
abbrev vertices := Freeze.vertices layout k (scalar (reference k) (reference k)) ∅

/-- The degree-one subspace in the field complex of Example E.2. -/
abbrev edges := Freeze.edges layout (R := system k) k ∅

/-- The relative face space of Example E.2. -/
abbrev faces := Space.G2 k layout.P (system k)

/-- The vertex differential in the field complex of Example E.2. -/
abbrev vertexD := Freeze.vertexD layout k (scalar (reference k) (reference k)) ∅

/-- The edge differential in the field complex of Example E.2. -/
abbrev edgeD := Freeze.edgeD layout k (scalar (reference k) (reference k)) ∅

/-- The actual linear quotient for the first cohomology of Example E.2. -/
abbrev Classes :=
  Freeze.classes layout (diagram k) k (scalar (reference k) (reference k)) ∅

/-- Read the quotient of Example E.2 in the additive cohomology group of Theorem 11.5. -/
def readClasses : Classes k ≃+ layout.H1 ∅ (diagram k) :=
  Freeze.readClasses layout (diagram k) k (scalar (reference k) (reference k)) ∅

/-- Remove a vacuous support or kernel condition in the calculation of Example E.2. -/
def fullSpace {B : Type*} [AddCommGroup B] [Module k B]
    (W : Submodule k B) (h : W = ⊤) : W ≃ₗ[k] B :=
  (LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv

/-- Evaluate an unrestricted family in the unique coordinate of Example E.2. -/
private def coordinate {ι : Type*} [Unique ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (lines : ∀ i, M i ≃ₗ[k] k)
    (W : Submodule k (∀ i, M i)) (h : W = ⊤) : W ≃ₗ[k] k :=
  ((fullSpace k W h).trans (LinearEquiv.piCongrRight lines)).trans
    (LinearEquiv.funUnique ι k k)

/-- Every loop coordinate is permitted because Example E.2 has no fixed or forbidden edges. -/
theorem edges_eq_top : edges k = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro h
  change h ∈ layout.C1 (system k) ∅
  refine ⟨?_, fun e => False.elim e.property⟩
  change layout.P.cut1 (system k) h = 0
  exact funext fun e => False.elim e.property

/-- Every vertex coordinate is permitted because the edge condition is unrestricted. -/
theorem vertices_eq_top : vertices k = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro b
  change b ∈ layout.C0 (system k) ∅
  refine ⟨?_, Submodule.eq_top_iff'.mp (edges_eq_top k) ((system k).d0 b)⟩
  change layout.P.cut0 (system k) b = 0
  exact funext fun v => False.elim v.property

/-- In Example E.2 the vertex space is one copy of the given field. -/
def vertexCoordinate : vertices k ≃ₗ[k] k :=
  coordinate k (line (reference k) (reference k)) (vertices k) (vertices_eq_top k)

/-- In Example E.2 the edge space is one copy of the same field. -/
def edgeCoordinate : edges k ≃ₗ[k] k :=
  letI : Unique (Edge Vertex) := ⟨⟨loop⟩, eq_loop⟩
  coordinate k (ι := Edge Vertex) (M := fun e => (system k).A e.2.1)
    (fun e => line (reference k) (reference k) e.2.1) (edges k) (edges_eq_top k)

/-- The absence of face names forces the degree-two group of Example E.2 to be zero. -/
theorem faces_eq_bot : faces k = ⊥ := by
  apply (faces k).eq_bot_iff.mpr
  intro h _
  exact funext fun f => Empty.elim f

/-- Example E.2 has zero vertex differential because both ends use the same coordinate and
the actual loop transport is the identity. -/
theorem vertexD_zero : vertexD k = 0 := by
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  funext e
  obtain rfl := eq_loop e
  change (system k).d0 b.val loop = 0
  rw [Selection.d0_edge, transport, sub_self]

/-- The degree-one differential of Example E.2 lands in the zero face group. -/
theorem edgeD_zero : edgeD k = 0 := by
  haveI : Subsingleton ↥(faces k) := Submodule.subsingleton_iff_eq_bot.mpr (faces_eq_bot k)
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- The map into the actual kernel used by §11 is also zero. -/
theorem cycleD_zero :
    Freeze.cycleD layout (diagram k) k (scalar (reference k) (reference k)) ∅ = 0 := by
  apply LinearMap.ext
  intro b
  exact Subtype.ext (DFunLike.congr_fun (vertexD_zero k) b)

end SHIGURE.LoopCohomology
