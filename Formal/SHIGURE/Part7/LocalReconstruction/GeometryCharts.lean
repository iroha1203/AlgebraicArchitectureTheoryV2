import Formal.SHIGURE.Part7.LocalReconstruction.GeometryStructure
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryPolynomials
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChartQuotients

/-! # Raw charts, vanishing tests and restriction maps (Example 22.2b)

## Implementation notes

The polynomial variables are the raw coordinate names. Each coordinate
has its own local-data type. The common label type is arbitrary, and a
singleton gives the unlabelled case. The ideal test is on each generator
after substitution, with no quotient or restriction homomorphism in the
input. Its equivalent vanishing test gives the actual chart ring maps.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

/-- All primitive type names and coordinate labels of one chart. -/
structure Names (L : Type u) where
  /-- Variable names. -/
  Coord : Type u
  /-- The local data for an individual variable. -/
  LocalData : Coord → Type u
  /-- The namespace of a coordinate. -/
  label : Coord → L
  /-- Names of the specified generators. -/
  Relation : Type u

/-- Recover the type of variables before querying the labels and dependent types. -/
def Names.rows (L : Type u) : Rows (Names L) :=
  ((Rows.point (Type u)).next
    (V := fun I => (I → Type u) × (I → L) × Type u)
    (fun I => (Rows.entries fun _ : I => Type u).pair
      ((Rows.graph I L).pair (Rows.point (Type u))))).pack
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun t => ⟨t.Coord, t.LocalData, t.label, t.Relation⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Unchecked primitive polynomials of all charts. -/
structure Raw {L C : Type u} (E : C → C → Type u) (N : C → Names L)
    (R : Type v) [CommRing R] where
  /-- Relations before passage to the quotient. -/
  relation : ∀ c, (N c).Relation → MvPolynomial (N c).Coord R
  /-- The polynomial image of each variable for each actual restriction. -/
  image : ∀ {i j}, E i j → (N j).Coord → MvPolynomial (N i).Coord R

namespace Raw

variable {L C : Type u} {E : C → C → Type u} {N : C → Names L} {R : Type v} [CommRing R]

/-- Reconstruct each relation and variable image from finitely supported coefficients. -/
def entries (E : C → C → Type u) (N : C → Names L) (R : Type v) [CommRing R] :
    Rows (Raw E N R) :=
  ((Rows.family fun c => Coefficients.tuple R (N c).Coord (N c).Relation).pair
    (Rows.family fun i => Rows.family fun j => Rows.family fun _ : E i j =>
      Coefficients.tuple R (N i).Coord (N j).Coord)).pack
    { toFun := fun x => ⟨x.1, fun {i j} => x.2 i j⟩
      invFun := fun p => (p.relation, @p.image)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (p : Raw E N R)

/-- The raw substitution homomorphism is forced by the variable images. -/
def substitute {i j} (f : E i j) :
    MvPolynomial (N j).Coord R →+* MvPolynomial (N i).Coord R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (p.image f)

/-- A chart substitution leaves each coefficient unchanged. -/
theorem substitute_C {i j} (f : E i j) (a : R) :
    p.substitute f (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- Substitution on a coordinate is exactly the reconstructed polynomial. -/
theorem substitute_X {i j} (f : E i j) (a : (N j).Coord) :
    p.substitute f (MvPolynomial.X a) = p.image f a :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- Every raw relation and restriction condition is tested before forming the quotient. -/
structure Valid (s : Composition E) : Prop where
  /-- Substitution sends the specified generators into the generated ideal. -/
  stable : ∀ {i j} (f : E i j) k,
    p.substitute f (p.relation j k) ∈ Chart.relations (p.relation i)
  /-- The identity restriction fixes the original polynomial, including all coefficients. -/
  unit : ∀ i a, p.substitute (s.unit i) a = a
  /-- Restriction respects contravariant composition before the quotient. -/
  mul : ∀ {i j k} (f : E i j) (g : E j k) a,
    p.substitute (s.mul f g) a = p.substitute f (p.substitute g a)

/-- Reconstruction with all the raw conditions imposed on coefficient answers. -/
def rows (s : Composition E) (N : C → Names L) (R : Type v) [CommRing R] :
    Rows {p : Raw E N R // p.Valid s} :=
  (entries E N R).check fun p => p.Valid s

/-- The recovered ring at a chart. -/
abbrev Sections (i : C) := Chart.Ring (p.relation i)

/-- Presentation stability is exactly the vanishing test on the recovered generators. -/
theorem stable_iff {i j} (f : E i j) (k : (N j).Relation) :
    p.substitute f (p.relation j k) ∈ Chart.relations (p.relation i) ↔
      Chart.project (p.relation i) (p.substitute f (p.relation j k)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.symm

variable {s : Composition E} (h : p.Valid s)

/-- The restriction of an actual quotient class, defined by its raw variable images. -/
def restrict (h : p.Valid s) {i j} (f : E i j) : p.Sections j →+* p.Sections i :=
  Chart.descend (p.relation j)
    ((Chart.project (p.relation i)).comp (p.substitute f))
    (fun k => (p.stable_iff f k).mp (h.stable f k))

/-- Simplify a restriction on a projected representative to raw substitution and projection. -/
@[simp] theorem restrict_project {i j} (f : E i j) (a : MvPolynomial (N j).Coord R) :
    p.restrict h f (Chart.project (p.relation j) a) =
      Chart.project (p.relation i) (p.substitute f a) := rfl

/-- Identity restriction on the entire chart ring. -/
theorem restrict_unit (i : C) (x : p.Sections i) :
    p.restrict h (s.unit i) x = x := by
  obtain ⟨a, rfl⟩ := Chart.onto _ x
  rw [restrict_project, h.unit]

/-- The actual ring restrictions compose contravariantly. -/
theorem restrict_mul {i j k} (f : E i j) (g : E j k) (x : p.Sections k) :
    p.restrict h (s.mul f g) x = p.restrict h f (p.restrict h g x) := by
  obtain ⟨a, rfl⟩ := Chart.onto _ x
  rw [restrict_project, h.mul, restrict_project, restrict_project]

end Raw

end SHIGURE.Reconstruction.Geometry
