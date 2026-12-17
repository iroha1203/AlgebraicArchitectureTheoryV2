import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeSupport

/-! # Transporting closed pieces through the subdivision of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- A region gains the interior vertex exactly when it uses the split edge. -/
def points (U : Closed K) : Set (Node e)
  | .old x => x ∈ U.vertices
  | .mid => e ∈ U.edges

/-- The preimage of the old edges has both endpoints in the new region. -/
theorem endpoints (U : Closed K) (a : Edge (Node e)) (ha : project e a ∈ U.edges) :
    a.1 ∈ points e U ∧ a.2.1 ∈ points e U := by
  rcases cases_edge e a with ⟨b,rfl⟩ | rfl | rfl
  · exact U.edge b.val ha
  · exact ⟨(U.edge e ha).1, ha⟩
  · exact ⟨ha, (U.edge e ha).2⟩

/-- Replace the edges of any piece, including all occurrences in
both face words and the contexts of each three-cell. -/
def part (U : Closed K) : Closed (shape e K) where
  vertices := points e U
  edges := project e ⁻¹' U.edges
  faces := Sum.inl '' U.faces
  triples := U.triples
  edge := endpoints e U
  face := by
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨s,t,p,q⟩ := U.face f hf
    have h := fun b => (along_word e U.edges b).mpr
    exact ⟨s, t, (insert e).along h p, (insert e).along h q⟩
  triple := by
    intro g hg
    obtain ⟨s,t,p,q,a,b⟩ := U.triple g hg
    have h := fun b => (along_word e U.edges b).mpr
    exact ⟨s, t, (insert e).along h p, (insert e).along h q,
      (insert e).during K (extra e) U.faces h a, (insert e).during K (extra e) U.faces h b⟩

/-- The old vertex test is unchanged. -/
theorem part_old (U : Closed K) (x : V) :
    Node.old x ∈ (part e U).vertices ↔ x ∈ U.vertices := Iff.rfl

/-- A surviving edge belongs to exactly the same pieces. -/
theorem part_keep (U : Closed K) (b : Rest e) :
    keep e b ∈ (part e U).edges ↔ b.val ∈ U.edges := Iff.rfl

/-- No shared occurrence of any new datum appears if the chosen
edge is not shared. This applies also to the fixed part. -/
theorem outside (W : Closed K) (h : e ∉ W.edges) :
    Node.mid ∉ (part e W).vertices ∧
    first e ∉ (part e W).edges ∧ second e ∉ (part e W).edges := ⟨h,h,h⟩

/-- In every region containing the original edge the new vertex and
both segments are present. -/
theorem inside (U : Closed K) (h : e ∈ U.edges) :
    Node.mid ∈ (part e U).vertices ∧
    first e ∈ (part e U).edges ∧ second e ∈ (part e U).edges := ⟨h,h,h⟩

end SHIGURE.Ariadne.Subdivision
