import Formal.SHIGURE.Part4.Ariadne.ObserveInputRestriction
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Restriction of obstruction classes in Theorem 11.24

## Implementation notes

The theorem uses the cokernel of the permitted edge differential on all
relative face cochains. Passing to degree-two cohomology would require
a cocycle proof for each representative.
-/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate) (U : Closed K) (A : Set U.edges)

variable (h : ∀ x, read L R S U x ∈ permitted L R U A)

/-- The permission inclusion in Theorem 11.24 lets face restriction
descend through the images of the two permitted differentials. -/
def restrictClass : (L.C2 R ⧸ (L.d1 R S).range) →+
    (LocalKernel.C2 L.P U R ⧸ (localD L R U A).range) :=
  QuotientAddGroup.map (L.d1 R S).range (localD L R U A).range (r2 L R U) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨r1 L R S U A h x, (commutes L R S U A h x).symm⟩)

/-- Compute `restrictClass` on any relative face representative. -/
theorem restrictClass_mk (z : L.C2 R) :
    restrictClass L R S U A h (QuotientAddGroup.mk' (L.d1 R S).range z) =
      QuotientAddGroup.mk' (localD L R U A).range (r2 L R U z) := rfl

variable {R} (H : Frame K R)

/-- The global defect of the fixed frame modulo changes allowed by the global scope. -/
def fullClass (e : L.P.Fixed H) : L.C2 R ⧸ (L.d1 R S).range :=
  QuotientAddGroup.mk' (L.d1 R S).range (L.P.defect H e)

/-- The observed defect modulo changes allowed by the local scope. -/
def localClass (e : L.P.Fixed H) : LocalKernel.C2 L.P U R ⧸ (localD L R U A).range :=
  QuotientAddGroup.mk' (localD L R U A).range (LocalKernel.defect L.P U H e)

/-- Theorem 11.24 on representatives supplied by the same fixed frame. -/
theorem restrictClass_fullClass (e : L.P.Fixed H) :
    restrictClass L R S U A h (fullClass L S H e) = localClass L U A H e :=
  (restrictClass_mk L R S U A h (L.P.defect H e)).trans
    (congrArg (QuotientAddGroup.mk' (localD L R U A).range) (defect L U H e))

include h in
/-- Theorem 11.24. A nonzero local obstruction detects a nonzero global
obstruction whenever global permissions restrict to local permissions. -/
theorem fullClass_ne_zero_of_localClass_ne_zero (e : L.P.Fixed H)
    (hne : localClass L U A H e ≠ 0) : fullClass L S H e ≠ 0 := by
  intro hz
  apply hne
  rw [← restrictClass_fullClass L S U A h H e, hz, map_zero]

end SHIGURE.Ariadne.Observation
