import Formal.SHIGURE.Part4.Ariadne.SubdivisionSharedExternal

/-! # The unchanged external region of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

universe l o
variable {U : Type l} {N : Type o} (a : U → Rest e) (b : N → V)
variable {J : Type*} [Groupoid J] {I : Type*} {A : I → Type*} [∀ d, Zero (A d)]
  (γ : J ⥤ Expose.Reading (∀ u, R.A (a u).val.2.1) (∀ n, Vertical p (X (b n))))
  (v : ∀ d, J → A d) (P : Set L.Candidate) (T : Set I)

/-- The external object and every external reidentification are
unchanged when contracting inside the strict pullback. -/
theorem external_shrink :
    let E := F.externalEquivalence L h S H a b γ v P T
    (∀ x, (E.functor.obj x).right = x.right) ∧
    (∀ x y (f : x ⟶ y), StrictPair.right (E.functor.map f) = StrictPair.right f) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

/-- Extending by the zero section likewise preserves all external
components, including the actual arrows in the ambient groupoid. -/
theorem external_insertZero :
    let E := F.externalEquivalence L h S H a b γ v P T
    (∀ x, (E.inverse.obj x).right = x.right) ∧
    (∀ x y (f : x ⟶ y), StrictPair.right (E.inverse.map f) = StrictPair.right f) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

end Factor

end SHIGURE.Ariadne.Subdivision
