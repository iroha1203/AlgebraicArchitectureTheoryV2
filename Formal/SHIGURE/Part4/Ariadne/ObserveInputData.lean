import Formal.SHIGURE.Part4.Ariadne.LocalKernelDefect
import Formal.SHIGURE.Part4.Ariadne.ScopeComplex

/-! # Local permissions on a closed presentation in Theorem 11.24 -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)

/-- The local permission set lists all allowed edges of U, including
always allowed edges. Fixed edges still have zero correction. -/
def permitted : AddSubgroup (LocalKernel.C1 L.P U R) where
  carrier := {x | ∀ e ∉ A, x.val e = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy e he
    change x.val e + y.val e = 0
    rw [hx e he,hy e he,add_zero]
  neg_mem' := by
    intro x hx e he
    change -x.val e = 0
    rw [hx e he,neg_zero]

/-- Apply the local differential to an allowed correction. -/
def localD : permitted L R U A →+ LocalKernel.C2 L.P U R :=
  (LocalKernel.d1 L.P U R).comp (permitted L R U A).subtype

/-- Read a global correction on all retained edges. -/
def read : L.C1 R S →+ LocalKernel.C1 L.P U R :=
  (LocalKernel.cut1 L.P U R).comp
    (AddMonoidHom.mk' (fun x : L.C1 R S => (⟨x.val,x.property.1⟩ : L.P.rel1 R)) fun _ _ => rfl)

/-- The permission hypothesis is precisely the forbidden-coordinate test. -/
theorem compatible_iff :
    (∀ x, read L R S U x ∈ permitted L R U A) ↔
      ∀ e : U.edges, e ∉ A → ∀ x : L.C1 R S, x.val e.val = 0 :=
  ⟨fun h e he x => h x e he,fun h x e he => h e he x⟩

/-- If every locally forbidden edge is fixed or a globally forbidden
candidate, the required inclusion follows on the actual groups. -/
theorem compatible
    (h : ∀ e : U.edges, e ∉ A →
      e.val ∈ L.P.edges ∨ ∃ c : L.Candidate, c.val = e.val ∧ c ∉ S) :
    ∀ x, read L R S U x ∈ permitted L R U A := by
  rw [compatible_iff]
  intro e he x
  rcases h e he with hf | ⟨c,hc,hs⟩
  · exact congrFun (show L.P.cut1 R x.val = 0 from x.property.1) ⟨e.val,hf⟩
  · rw [← hc]
    exact x.property.2 c hs

end SHIGURE.Ariadne.Observation
