import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript
import Formal.SHIGURE.Part4.Ariadne.ScopeData

/-! # Relative coefficients with the actual permission set (Section 12.4)

## Implementation notes

Membership exposes the pointwise equation at every fixed or forbidden
cell directly. This lets the path and script inductions apply a section's
vanishing proof to the named cell and its membership proof. The lemma
`vanishOn_eq_pi` identifies this presentation with the usual dependent
product of zero submodules on the specified subset.
-/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (L : Layout K) (S : Set L.Candidate)

/-- Sections vanishing at the indicated cells. -/
def vanishOn {I : Type*} (A : I → ModuleCat.{v} k) (U : Set I) :
    Submodule k (∀ i, A i) where
  carrier := {a | ∀ i ∈ U, a i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb i hi := by rw [Pi.add_apply,ha i hi,hb i hi,add_zero]
  smul_mem' a _ h i hi := by rw [Pi.smul_apply,h i hi,smul_zero]

/-- The pointwise zero condition agrees with the standard product
constraint on exactly the indicated cells. -/
theorem vanishOn_eq_pi {I : Type*} (A : I → ModuleCat.{v} k) (U : Set I) :
    vanishOn A U = Submodule.pi U (fun i => (⊥ : Submodule k (A i))) := by
  apply Submodule.ext
  intro a
  simp only [Submodule.mem_pi,Submodule.mem_bot]
  rfl

/-- Edges where a modification must be zero, including the fixed edges. -/
def locked : Set (Edge V) :=
  L.P.edges ∪ (Subtype.val '' (Sᶜ : Set L.Candidate))

/-- Relative changes with permission set S. -/
abbrev allowed := vanishOn (fun e : Edge V => P.A e.2.1) (locked K L S)

/-- Relative vertex coefficients preserving all locked edge operations. -/
def vertices : Submodule k P.C0 :=
  vanishOn P.A L.P.vertices ⊓ (P.allowed K L S).comap P.d0

/-- The face coefficients are independent of the choice of permissions. -/
abbrev faces := vanishOn (fun i : K.F => P.A (K.tgt i)) L.P.faces

/-- The three-cell coefficients are also independent of those permissions. -/
abbrev triples := vanishOn (fun i : K.G => P.A (K.finish i)) L.P.triples

/-- Precisely the two edge conditions of (11.4), on the given coefficients. -/
theorem permitted (h : P.Values) : h ∈ P.allowed K L S ↔
    (∀ e ∈ L.P.edges, h e = 0) ∧ ∀ e : L.Candidate, e ∉ S → h e.val = 0 := by
  constructor
  · exact fun a => ⟨fun e he => a e (.inl he),fun e he => a _ (.inr ⟨e,he,rfl⟩)⟩
  · rintro ⟨a,b⟩ e (he | ⟨i,hi,rfl⟩)
    · exact a e he
    · exact b i hi

/-- In degree zero the restriction on edges applies to the differential. -/
theorem vertex_iff (b : P.C0) : b ∈ P.vertices K L S ↔
    (∀ i ∈ L.P.vertices, b i = 0) ∧ P.d0 b ∈ P.allowed K L S := Iff.rfl

end Core

end SHIGURE.AffineReduction
