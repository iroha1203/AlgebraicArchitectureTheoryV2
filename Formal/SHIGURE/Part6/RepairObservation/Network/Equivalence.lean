import Formal.SHIGURE.Part6.RepairObservation.Network.Realization

/-! # Equivalence with all actual repairs in Proposition 21.2

## Implementation notes

Compose the explicit inverse functors from the solution action with
the two directions of Theorem 11.5. Their strict inverse identities
give exact recovery on objects and morphisms without choosing a
representative in a connected component.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction

local notation "Ω" => F.Solutions L k lin C fixed aff S v

/-- Proposition 21.2. The action on equation (21.1) is equivalent to the
actual repair groupoid for each input and every permission set. -/
def equivalence : Ω ≌ Repair (F.frame v) L S :=
  (F.nativeEquivalence L k lin same C fixed aff S v).trans
    (solutionEquivalence (F.frame v) L S).symm

local notation "Ξ" => F.equivalence L k lin same C fixed aff S v

/-- Every object is sent to precisely the prescribed family of primitive
operations and lifts, respecting the bijection on objects. -/
theorem equivalence_obj (x : Ω) :
    (Ξ).functor.obj x = F.repairObjects L k lin same C fixed aff S v x := rfl

/-- In the inverse direction, the ratio of actual lifts recovers the
correction without changing its name or support. -/
theorem equivalence_inverse_value (a : Repair (F.frame v) L S) :
    (value ((Ξ).inverse.obj a)).val = a.coord := rfl

/-- Each morphism acts by the full vertical component read from its label. -/
theorem equivalence_app {x y : Ω} (f : x ⟶ y) (w : V) :
    ((Ξ).functor.map f).app w = (F.op v).vertical ((label f).val w) := rfl

/-- Every actual reidentification returns its original vertex vector. -/
theorem equivalence_inverse_label {x y : Repair (F.frame v) L S} (f : x ⟶ y) :
    (label ((Ξ).inverse.map f)).val = f.vertex := rfl

/-- The comparison recovers every point of the equation and every
translation strictly, including parallel translations with equal effects. -/
theorem equivalence_forward_inverse : (Ξ).functor ⋙ (Ξ).inverse = 𝟭 _ := by
  change F.native L k lin same C fixed aff S v ⋙
    (realizeFunctor (F.frame v) L S ⋙ solveFunctor (F.frame v) L S) ⋙
      F.readNative L k lin same C fixed aff S v = _
  rw [realize_solve_id, CategoryTheory.Functor.id_comp, F.native_read]

/-- The actual automorphisms, operations and lifts are recovered strictly. -/
theorem equivalence_inverse_forward : (Ξ).inverse ⋙ (Ξ).functor = 𝟭 _ := by
  change solveFunctor (F.frame v) L S ⋙
    (F.readNative L k lin same C fixed aff S v ⋙ F.native L k lin same C fixed aff S v) ⋙
      realizeFunctor (F.frame v) L S = _
  rw [F.read_native, CategoryTheory.Functor.id_comp, solve_realize_id]

/-- Proposition 21.2 supplies all actual reidentifications for prescribed
endpoints. It does not quotient the vertex space by the stabilizer. -/
theorem equivalence_hom_bijective (x y : Ω) :
    Function.Bijective ((Ξ).functor.map (X := x) (Y := y)) :=
  ((Ξ).fullyFaithfulFunctor.homEquiv (X := x) (Y := y)).bijective

end SHIGURE.Ariadne.InputFamily
