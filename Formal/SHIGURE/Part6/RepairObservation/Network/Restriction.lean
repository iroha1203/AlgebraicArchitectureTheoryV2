import Formal.SHIGURE.Part6.RepairObservation.Network.Scope
import Formal.SHIGURE.Part6.RepairObservation.Network.Restrictions

/-! # Naturality of equation (21.1) for restriction to any closed piece

## Implementation notes

The strict inverse identities of Proposition 21.2 allow comparison of
both directions with the local coordinate functor of Theorem 11.6.
The two components are the restrictions of the same global arrays.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a}


variable (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P) (U : Closed K)
open EquationAction

local notation "Ω" => F.Solutions L k lin C fixed aff S v
local notation "Ξ" => F.equivalence L k lin same C fixed aff S v
local notation "N" => F.native L k lin same C fixed aff S v

/-- The solution projection is componentwise on corrections. -/
theorem restrict_value (x : Ω) (e : U.edges) :
    ((N ⋙ restrictSolutions (F.frame v) L S U).obj x).h.val e = (value x).val e.val := rfl

/-- All vertex coordinates survive on the retained vertices, including
those on the endpoints of forbidden edges. -/
theorem restrict_label {x y : Ω} (f : x ⟶ y) (a : U.vertices) :
    ((N ⋙ restrictSolutions (F.frame v) L S U).map f).value.val a =
      (label f).val a.val := rfl

/-- Proposition 21.2. Actual restriction and the componentwise
restriction of (21.1) agree as functors into the local solution groupoid. -/
theorem equivalence_restrict :
    (Ξ).functor ⋙ restrictRepairs (F.frame v) L S U ⋙
        LocalRepair.solveFunctor (F.frame v) L.P U =
      N ⋙ restrictSolutions (F.frame v) L S U := by
  rw [solve_restrict]
  change N ⋙ (realizeFunctor (F.frame v) L S ⋙ solveFunctor (F.frame v) L S) ⋙
      restrictSolutions (F.frame v) L S U = _
  rw [realize_solve_id, CategoryTheory.Functor.id_comp]

/-- The same square for the inverse functor uses strict recovery, so
no choice of representatives on any subpresentation enters the result. -/
theorem equivalence_restrict_inverse :
    (Ξ).inverse ⋙ N ⋙ restrictSolutions (F.frame v) L S U =
      restrictRepairs (F.frame v) L S U ⋙ LocalRepair.solveFunctor (F.frame v) L.P U := by
  rw [← F.equivalence_restrict L k lin same C fixed aff S v U]
  change ((Ξ).inverse ⋙ (Ξ).functor) ⋙ restrictRepairs (F.frame v) L S U ⋙
    LocalRepair.solveFunctor (F.frame v) L.P U = _
  rw [F.equivalence_inverse_forward, CategoryTheory.Functor.id_comp]

end SHIGURE.Ariadne.InputFamily
