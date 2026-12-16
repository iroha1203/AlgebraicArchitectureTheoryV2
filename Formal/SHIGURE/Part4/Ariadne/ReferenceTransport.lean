import Formal.SHIGURE.Part4.Ariadne.ReferenceKernel

/-! # Kernel transport along actual paths in Setting 11.1 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Selection
variable (R : Selection p q X)

/-- The homomorphism of (11.1) for any path. -/
def rho (a : Path x y) : R.A x →+ R.A y :=
  (R.coordinates y).symm.toAddMonoidHom.comp
    ((Strong.transport (R.first a)).toAdditive.comp (R.coordinates x).toAddMonoidHom)

/-- The defining equation uses the actual included kernel automorphisms. -/
theorem rho_spec (a : Path x y) (b : R.A x) :
    R.path a ≫ R.act (R.rho a b) = R.act b ≫ R.path a :=
  Strong.transport_spec (R.first a) (R.vertical b)

/-- A transported element is determined by its action along the path. -/
theorem rho_unique (a : Path x y) (b : R.A x) {c : R.A y}
    (h : R.path a ≫ R.act c = R.act b ≫ R.path a) : c = R.rho a b :=
  R.cancel_act (R.first a) (h.trans (R.rho_spec a b).symm)

/-- The empty path has identity transport. -/
theorem rho_nil (b : R.A x) : R.rho (.nil : Path x x) b = b := by
  symm
  apply R.rho_unique
  change 𝟙 _ ≫ R.act b = R.act b ≫ 𝟙 _
  simp

/-- The operation on concatenated paths, before imposing face laws. -/
theorem path_comp (a : Path x y) (b : Path y z) :
    R.path (a.comp b) = R.path a ≫ R.path b := Operations.path_comp _ a b

/-- The transport of a concatenation is the composite in travel order. -/
theorem rho_comp (a : Path x y) (b : Path y z) (c : R.A x) :
    R.rho (a.comp b) c = R.rho b (R.rho a c) := by
  symm
  apply R.rho_unique
  rw [path_comp, Category.assoc, rho_spec, ← Category.assoc, rho_spec, Category.assoc]

/-- Kernel transport for one named edge. -/
def edgeRho (e : Edge V) : R.A e.1 →+ R.A e.2.1 := R.rho e.2.2.toPath

/-- Equation (11.1) at a single named edge. -/
theorem edge_spec (e : Edge V) (a : R.A e.1) :
    R.base e ≫ arrow (R.iota (R.edgeRho e a)) = arrow (R.iota a) ≫ R.base e := by
  obtain ⟨x, y, e⟩ := e
  have h := R.rho_spec e.toPath a
  rw [path, Operations.path_edge] at h
  exact h

end Selection
end SHIGURE.Ariadne
