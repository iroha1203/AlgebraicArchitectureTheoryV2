import Formal.SHIGURE.Part4.Ariadne.ScopeData
import Formal.SHIGURE.Part4.Ariadne.ReferenceExample

/-! # A relative vertex cochain excluded by (11.4)

## Implementation notes

Two vertices separate the fixed source from the free target. A loop
with identity transport would cancel the two endpoint contributions.
The unique edge from `false` to `true` is the only candidate. The
other three edges are always allowed. With no higher cells the change
of permission tests exactly the degree zero condition in Definition 11.4.
-/

noncomputable section
namespace SHIGURE.Ariadne.ScopeVertexExample
open CategoryTheory
universe u

/-- One named edge for each ordered pair, including loops. -/
def quiver : Quiver.{0} Bool where
  Hom _ _ := Unit

attribute [local instance] quiver

/-- The two-vertex presentation of Setting 11.1 with no face relations. -/
def cells : Cells.{0,0,0,0} Bool where
  F := Empty
  src := Empty.elim
  tgt := Empty.elim
  left f := Empty.elim f
  right f := Empty.elim f
  G := Empty
  start := Empty.elim
  finish := Empty.elim
  initial g := Empty.elim g
  final g := Empty.elim g
  upper g := Empty.elim g
  lower g := Empty.elim g

/-- The generators satisfy the finiteness hypothesis of Setting 11.1. -/
theorem cells_isFinite : cells.IsFinite where
  vertices := inferInstance
  edges := by change Finite (Σ _ : Bool, Σ _ : Bool, Unit); infer_instance
  faces := by change Finite Empty; infer_instance
  triples := by change Finite Empty; infer_instance

/-- Only the source is retained in the closed part of Construction 11.2. -/
def source : Closed cells where
  vertices := {false}
  edges := ∅
  faces := ∅
  triples := ∅
  edge _ h := False.elim h
  face _ h := False.elim h
  triple _ h := False.elim h

/-- The edge on which permission will vary. -/
def edge : Edge Bool := ⟨false, true, ()⟩

/-- All edges except the selected one belong to the always allowed class. -/
def layout : Layout cells where
  P := source
  candidates := {edge}
  outside _ _ h := False.elim h

/-- The candidate with its original name in the index type of (11.4). -/
def candidate : layout.Candidate := ⟨edge, rfl⟩

variable (G : Type u) [CommGroup G]

/-- Use the constant first projection of the reference example and
identity operations on all four edges of Setting 11.1. -/
def selection : Selection (ReferenceExample.p G) (𝟭 _) (fun _ : Bool => SingleObj.star G) where
  original _ := 𝟙 (SingleObj.star G)
  strong _ := Strong.iso _ (Iso.refl (SingleObj.star G))
  projected _ := Strong.iso _ (Iso.refl (SingleObj.star G))
  core _ := 1
  lift _ := 1
  over _ := map_one _
  comm _ := ⟨⟨fun a b => arrow_injective (@mul_comm G _ (arrow a) (arrow b))⟩⟩

/-- The reference lifts in this selection act trivially. -/
theorem base_eq_id (e : Edge Bool) : (selection G).base e = 𝟙 (SingleObj.star G) :=
  Category.id_comp (𝟙 (SingleObj.star G))

/-- Transport in (11.1) identifies the two copies of the same kernel. -/
theorem edge_transport (e : Edge Bool) (a : (selection G).A e.1) :
    (selection G).edgeRho e a = a := by
  symm
  apply (selection G).rho_unique e.2.2.toPath a
  rw [Selection.path_edge, base_eq_id, Category.id_comp, Category.comp_id]
  rfl

/-- The transport is bijective as required in Setting 11.1. -/
def frame : Frame cells (selection G) where
  bijective e := by
    have h : ⇑((selection G).edgeRho e) = id := funext (edge_transport G e)
    rw [h]
    exact Function.bijective_id
  compare f := Empty.elim f
  aligns f := Empty.elim f
  central f := Empty.elim f

/-- The empty set of three-cells satisfies the comparison law of Setting 11.1. -/
theorem coherent : (frame G).Coherent := fun g => Empty.elim g

/-- The reference family satisfies every retained law of Construction 11.2. -/
theorem fixed : layout.P.Fixed (frame G) := fun _ h => False.elim h

variable {G}

/-- Put the kernel element represented by the loop `g` at the free vertex. -/
def shift (g : G) : (selection G).C0 :=
  fun v => if v then ReferenceExample.coordinate CellExample.vertex g else 0

/-- Restriction to the fixed vertex loses the entire reidentification. -/
theorem shift_relative (g : G) : shift g ∈ layout.P.rel0 (selection G) := by
  change layout.P.cut0 (selection G) (shift g) = 0
  funext v
  change shift g v.val = 0
  have hv : v.val = false := v.property
  rw [hv]
  rfl

/-- The source contributes zero to (11.3), leaving the target value. -/
theorem d0_edge (g : G) : (selection G).d0 (shift g) edge = shift g true := by
  rw [Selection.d0_edge, show shift g edge.1 = 0 from rfl]
  rw [map_zero, sub_zero]
  rfl

/-- The actual corrected arrow in Lemma 11.3 has label `g` on the candidate. -/
theorem corrected_edge (g : G) :
    (selection G).base edge ≫ (selection G).act ((selection G).d0 (shift g) edge) = g := by
  rw [base_eq_id, Category.id_comp, d0_edge]
  rfl

/-- A nonidentity target action changes the forbidden edge in Definition 11.4. -/
theorem shift_not_mem_empty (g : G) (hg : g ≠ 1) :
    shift g ∉ layout.C0 (selection G) ∅ := by
  intro h
  have hz : (selection G).d0 (shift g) edge = 0 := h.2.2 candidate (fun k => k)
  have eq := corrected_edge g
  rw [hz, Selection.act_zero, Category.comp_id, base_eq_id] at eq
  exact hg eq.symm

/-- Authorizing the candidate admits the same cochain into degree zero of (11.4). -/
theorem shift_mem_univ (g : G) : shift g ∈ layout.C0 (selection G) Set.univ := by
  refine ⟨shift_relative g, ?_⟩
  change (selection G).d0 (shift g) ∈ layout.C1 (selection G) Set.univ
  refine ⟨?_, fun _ h => (h trivial).elim⟩
  change layout.P.cut1 (selection G) ((selection G).d0 (shift g)) = 0
  exact funext fun e => False.elim e.property

end SHIGURE.Ariadne.ScopeVertexExample
