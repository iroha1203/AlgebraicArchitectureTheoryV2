import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTables
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient

/-! # Finite generators, relations and naturality in Theorem 23.2

## Implementation notes

The indexing category is the actual quotient of the category of paths.
Only generators and the specified pairs of parallel paths are enumerated.
The fixed category gets its own generators and a specified path of the
ambient diagram for each of them. Its relation need not be finite.
-/

universe u v w z

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation

/-- Separate enumerations of the vertices and the typed generating edges.
The same input format can be used independently for the two graphs. -/
structure Generators (V : Type u) [Quiver.{v} V] where
  /-- All vertices, with no implicit nonemptiness assumption. -/
  vertices : Enumeration V
  /-- Lookup for indexed tables. -/
  vertexEq : DecidableEq V
  /-- Parallel named generators, with their actual source and target. -/
  arrows : ∀ a b : V, Enumeration (a ⟶ b)
  /-- Lookup for parallel names. -/
  arrowEq : ∀ a b : V, DecidableEq (a ⟶ b)

namespace Generators

variable {V : Type u} [Quiver.{v} V] (d : Generators V)

/-- A named generator with both of its endpoints. -/
abbrev Edge (V : Type u) [Quiver.{v} V] := Σ a b : V, (a ⟶ b)

/-- No path or composite is needed as an extra name in this traversal. -/
def edges : Enumeration (Edge V) :=
  sigma d.vertices fun a => sigma d.vertices fun b => d.arrows a b

/-- Compare two generator tags by their endpoints and the actual edge names. -/
def edgeEq : DecidableEq (Edge V) :=
  letI := d.vertexEq
  letI := d.arrowEq
  inferInstanceAs (DecidableEq (Σ a b : V, (a ⟶ b)))

/-- All typed edge assignments, allowing empty value sets. -/
def families {Y : Edge V → Type w} (e : ∀ x, Enumeration (Y x)) :
    Enumeration (∀ x, Y x) :=
  letI := d.edgeEq
  d.edges.pi e

end Generators

namespace Presentation

variable {V : Type u} [Quiver.{v} V] (R : HomRel (Paths V))

/-- A specified pair of parallel paths, before congruence closure. -/
abbrev Equation := Σ a b : Paths V, {p : (a ⟶ b) × (a ⟶ b) // R p.1 p.2}

/-- The category presented by the chosen graph and the given relation. -/
abbrev Shape := CategoryTheory.Quotient R

/-- A visible vertex as an object in the quotient. -/
def vertex (a : V) : Shape R := (CategoryTheory.Quotient.functor R).obj ((Paths.of V).obj a)

/-- The original generator, as a morphism in the shape. -/
def edge {a b : V} (e : a ⟶ b) : vertex R a ⟶ vertex R b :=
  (CategoryTheory.Quotient.functor R).map ((Paths.of V).map e)

/-- The composite indexed by a given finite path. -/
def path {a b : V} (p : Quiver.Path a b) : vertex R a ⟶ vertex R b :=
  (CategoryTheory.Quotient.functor R).map p

variable {C : Type w} [Category.{z} C]

/-- Restrict a diagram to its vertices and named edges. -/
def read (X : Shape R ⥤ C) : V ⥤q C where
  obj a := X.obj (vertex R a)
  map e := X.map (edge R e)

/-- Evaluating a restricted diagram on any path recovers the original composite. -/
theorem read_path (X : Shape R ⥤ C) {a b : V} (p : Quiver.Path a b) :
    (Paths.lift (read R X)).map p = X.map (path R p) := by
  induction p with
  | nil => exact (X.map_id _).symm
  | cons p e ih =>
    rw [Paths.lift_cons, ih]
    exact (X.map_comp (path R p) (edge R e)).symm

/-- Recover an actual diagram from named edges passing all listed relations. -/
def lift (F : V ⥤q C) (h : ∀ r : Equation R,
    (Paths.lift F).map r.2.2.val.1 = (Paths.lift F).map r.2.2.val.2) :
    Shape R ⥤ C :=
  CategoryTheory.Quotient.lift R (Paths.lift F)
    (fun a b p q hr => h ⟨a, b, (p,q), hr⟩)

/-- The diagram has precisely the prescribed value on every generator. -/
theorem lift_edge (F : V ⥤q C) (h) {a b : V} (e : a ⟶ b) :
    (lift R F h).map (edge R e) = F.map e :=
  Paths.lift_toPath F e

/-- The quotient satisfies every consequence of the listed path equations. -/
theorem lift_path_eq (F : V ⥤q C)
    (h : ∀ r : Equation R,
      (Paths.lift F).map r.2.2.val.1 = (Paths.lift F).map r.2.2.val.2) {a b : V} (p q : Quiver.Path a b)
    (eq : path R p = path R q) : (Paths.lift F).map p = (Paths.lift F).map q :=
  congrArg (lift R F h).map eq

/-- Agreement on the finite presentation determines the entire diagram. -/
theorem unique (F : V ⥤q C) (h) (X : Shape R ⥤ C) (eq : read R X = F) :
    X = lift R F h :=
  CategoryTheory.Quotient.lift_unique R (Paths.lift F) _ X
    (Paths.lift_unique F (CategoryTheory.Quotient.functor R ⋙ X) eq)

/-- Restricting any actual diagram satisfies each of the defining equations. -/
theorem read_equation (X : Shape R ⥤ C) (r : Equation R) :
    (Paths.lift (read R X)).map r.2.2.val.1 = (Paths.lift (read R X)).map r.2.2.val.2 := by
  rcases r with ⟨a,b,⟨p,q⟩,h⟩
  change (Paths.lift (read R X)).map p = (Paths.lift (read R X)).map q
  rw [read_path, read_path]
  exact congrArg X.map (CategoryTheory.Quotient.sound R h)

/-- The object part of diagram recovery is an equivalence, with no bound on the number of paths. -/
def diagramEquiv :
    {F : V ⥤q C // ∀ r : Equation R,
      (Paths.lift F).map r.2.2.val.1 = (Paths.lift F).map r.2.2.val.2} ≃ (Shape R ⥤ C) where
  toFun f := lift R f.val f.property
  invFun X := ⟨read R X, read_equation R X⟩
  left_inv f := Subtype.ext (Paths.lift_spec f.val)
  right_inv X := (unique R _ _ X rfl).symm

variable {R} {X Y : Shape R ⥤ C}

/-- Naturality on the generating edges implies naturality on every quotient arrow.
The proof first descends to a representative and then inducts on its length. -/
theorem naturality (f : ∀ a : V, X.obj (vertex R a) ⟶ Y.obj (vertex R a))
    (h : ∀ a b : V, ∀ e : a ⟶ b, X.map (edge R e) ≫ f b = f a ≫ Y.map (edge R e))
    {a b : Shape R} (p : a ⟶ b) :
    X.map p ≫ f b.as = f a.as ≫ Y.map p := by
  induction p using CategoryTheory.Quotient.induction with
  | h p =>
    induction p using Paths.induction with
    | id =>
      rename_i a
      rw [(CategoryTheory.Quotient.functor R).map_id, X.map_id]
      exact (Category.id_comp (f a)).trans ((Category.comp_id (f a)).symm.trans
        (congrArg (f a ≫ ·) (Y.map_id (vertex R a)).symm))
    | comp q e ih =>
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
      exact (congrArg (X.map ((CategoryTheory.Quotient.functor R).map q) ≫ ·) (h _ _ e)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Y.map (edge R e)) ih).trans (Category.assoc _ _ _)))

/-- The comparison data are exactly vertex isomorphisms with the generator squares. -/
abbrev Components (X Y : Shape R ⥤ C) :=
  {f : ∀ a : V, X.obj (vertex R a) ≅ Y.obj (vertex R a) //
    ∀ a b : V, ∀ e : a ⟶ b,
      X.map (edge R e) ≫ (f b).hom = (f a).hom ≫ Y.map (edge R e)}

/-- Recover every natural comparison, in both directions, from its named components. -/
def comparisonEquiv (X Y : Shape R ⥤ C) : Components X Y ≃ (X ≅ Y) where
  toFun f := NatIso.ofComponents (fun a => f.val a.as)
    (fun p => naturality (X := X) (Y := Y) (fun i => (f.val i).hom) f.property p)
  invFun h := ⟨fun a => h.app (vertex R a), fun _ _ e => h.hom.naturality (edge R e)⟩
  left_inv _ := Subtype.ext (funext fun _ => Iso.ext rfl)
  right_inv _ := Iso.ext (NatTrans.ext (funext fun _ => rfl))

end Presentation

end SHIGURE.FiniteDetermination.Search
