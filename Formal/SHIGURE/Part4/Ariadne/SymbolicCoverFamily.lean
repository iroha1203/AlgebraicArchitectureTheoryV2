import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverChart

/-! # Composition before parameter evaluation in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber Assembly CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {P : Type y} [AddCommGroup P] [Module k P]

variable (C : J → Plan k L R P) (v : P)

/-- Glue generated coordinates over a common parameter. All tests
are made on the original public entries of the symbolic objects,
before calling a chart or recovering any operations. -/
@[ext]
structure Family (S : Set L.Candidate) where
  /-- A symbolic point over the same ambient value in every region. -/
  point : ∀ i, (C i).Obj v
  /-- A forbidden candidate has zero public value on every occurrence. -/
  allowed : ∀ i (d : L.Candidate) (h : d.val ∈ (C i).U.edges), d ∉ S →
    (C i).value v (point i) ⟨d.val, h⟩ = 0
  /-- The shared corrections agree as actual values. -/
  agree : ∀ i j (d : Edge V) (hi : d ∈ (C i).U.edges) (hj : d ∈ (C j).U.edges),
    (C i).value v (point i) ⟨d, hi⟩ = (C j).value v (point j) ⟨d, hj⟩

variable {C v} {S : Set L.Candidate}

/-- Keep every vertex correction, with its literal shared label. -/
structure Comparison (a b : Family C v S) where
  /-- A local comparison in each symbolic fiber. -/
  part : ∀ i, a.point i ⟶ b.point i
  /-- All occurrences of a vertex have the same label. -/
  agree : ∀ i j (x : V) (hi : x ∈ (C i).U.vertices) (hj : x ∈ (C j).U.vertices),
    ((C i).vertex v (part i)).val ⟨x, hi⟩ = ((C j).vertex v (part j)).val ⟨x, hj⟩

/-- Local arrows with the same components determine a unique comparison. -/
theorem Comparison.ext {a b : Family C v S} {f g : Comparison a b}
    (h : ∀ i, f.part i = g.part i) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  have e : f = g := funext h
  subst g
  rfl

end SHIGURE.Ariadne.Symbolic
