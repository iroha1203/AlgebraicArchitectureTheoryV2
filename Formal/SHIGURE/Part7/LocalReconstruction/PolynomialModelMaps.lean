import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialModels
import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialComparisons

/-! # All comparisons of local free polynomial models

## Implementation notes

Theorem 22.2a(3) imposes the primitive equations of Construction 7.5 on
singleton readings at each test. The arrow data are separately linear
graphs at each sort. Their relational composite uses every possible
intermediate tuple. The Part 3 category supplies the proofs that these
composites preserve the original primitives. No invertibility or common
rank is needed.
-/

universe u

namespace SHIGURE.Reconstruction.Polynomial.ModelTable

open CategoryTheory PolynomialRealizations SemanticChanges

noncomputable section

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- A tuple of linear graph families indexed by the original sorts. -/
abbrev Components (X Y : ModelTable R T) :=
  ∀ s, LinearGraph R (ULift.{u} (Fin (X.rank s))) (ULift.{u} (Fin (Y.rank s)))

variable {X Y Z : ModelTable R T}

/-- The actual carrier function read from the finite linear comparison tables. -/
def Components.app (F : Components X Y) (A : Type u) [CommRing A] [Algebra R A]
    (s : T.signature.SortType) (x : Fin (X.rank s) → A) : Fin (Y.rank s) → A :=
  fun j => (F s).graph.app A (fun i => x i.down) ⟨j⟩

/-- Linear comparison graphs subject to the operation and quantity equations
at each test algebra. These conditions are on the directly evaluated tables. -/
@[ext] structure Hom (X Y : ModelTable R T) where
  /-- All finite linear comparison tables at each original sort. -/
  components : Components X Y
  /-- The original Part 3 preservation equations on raw carrier functions. -/
  preserves (A : CommAlgCat.{u} R) :
    PrimitivePreserves (Interpretation.identity T) (X.evaluate A) (Y.evaluate A)
      (components.app A)

namespace Hom

/-- Evaluate the component tables on unlifted assignments of the original ranks. -/
def app (F : Hom X Y) (A : Type u) [CommRing A] [Algebra R A] :=
  F.components.app A

/-- Pointwise equality on all tests and all sorts detects every finite graph slot. -/
theorem ext_app {F G : Hom X Y}
    (h : ∀ (A : CommAlgCat.{u} R) (s : T.signature.SortType) (x : Fin (X.rank s) → A),
      F.app A s x = G.app A s x) : F = G := by
  apply Hom.ext
  funext s
  apply LinearGraph.ext
  apply Graph.ext
  intro A x
  funext j
  exact congrFun (h A s (fun i => x ⟨i⟩)) j.down

/-- A primitive-preserving natural linear family assembled from the graphs. -/
def assemble (F : Hom X Y) : X.assemble ⟶ Y.assemble :=
  ⟨fun s => (F.components s).natural, fun A _ _ => F.preserves (CommAlgCat.of R A)⟩

/-- Assembly keeps every pointwise value at every original sort. -/
theorem assemble_app (F : Hom X Y) (A : Type u) [CommRing A] [Algebra R A]
    (s : T.signature.SortType) (x : Fin (X.rank s) → A) :
    F.assemble.val.app A s x = F.app A s x := rfl

/-- Read every arrow between the assembled models, keeping all linear graph slots. -/
def read (f : X.assemble ⟶ Y.assemble) : Hom X Y where
  components s := LinearGraph.read (f.val s)
  preserves A := by
    have e : Components.app (X := X) (Y := Y)
        (fun s => LinearGraph.read (f.val s)) A = f.val.app A := by
      funext s x j
      exact congrFun (LinearGraph.app_read (f.val s) A (fun i => x i.down)) ⟨j⟩
    rw [e]
    exact f.property A

/-- Simp evaluates a read comparison by its linear component at the specified sort. -/
@[simp] theorem app_read (f : X.assemble ⟶ Y.assemble) (A : Type u)
    [CommRing A] [Algebra R A] (s : T.signature.SortType) (x : Fin (X.rank s) → A) :
    (read f).app A s x = f.val.app A s x :=
  funext fun j => congrFun (LinearGraph.app_read (f.val s) A (fun i => x i.down)) ⟨j⟩

/-- Simp cancels assembly after reading and leaves the original comparison family. -/
@[simp] theorem assemble_read (f : X.assemble ⟶ Y.assemble) : (read f).assemble = f :=
  NaturalModels.hom_ext fun A _ _ => app_read f A

/-- Simp cancels reading after assembly and leaves all the local comparison tables. -/
@[simp] theorem read_assemble (F : Hom X Y) : read F.assemble = F :=
  ext_app fun A => app_read F.assemble A

/-- Theorem 22.2a(3). Every Hom is recovered, including noninvertible comparisons. -/
def equiv (X Y : ModelTable R T) : Hom X Y ≃ (X.assemble ⟶ Y.assemble) where
  toFun := assemble
  invFun := read
  left_inv := read_assemble
  right_inv := assemble_read

/-- The comparison table for the identity uses the diagonal graph at each sort. -/
def identity (X : ModelTable R T) : Hom X X where
  components _ := LinearGraph.identity R _
  preserves A := by
    have e : Components.app (X := X) (Y := X)
        (fun _ => LinearGraph.identity R _) A = (𝟙 X.assemble : X.assemble ⟶ X.assemble).val.app A := by
      funext s x j
      simp only [Components.app, LinearGraph.identity_graph, Graph.app_identity]
      rfl
    rw [e]
    exact (𝟙 X.assemble : X.assemble ⟶ X.assemble).property A

/-- Relational composition on the underlying graphs preserves the primitive equations. -/
def comp (F : Hom X Y) (G : Hom Y Z) : Hom X Z where
  components s := (F.components s).comp (G.components s)
  preserves A := by
    have e : Components.app (X := X) (Y := Z)
        (fun s => (F.components s).comp (G.components s)) A =
          (F.assemble ≫ G.assemble).val.app A := by
      funext s x j
      simp only [Components.app, LinearGraph.comp_graph, Graph.app_comp]
      rfl
    rw [e]
    exact (F.assemble ≫ G.assemble).property A

/-- Simp removes the diagonal comparison at a sort and leaves the input tuple. -/
@[simp] theorem app_identity (A : Type u) [CommRing A] [Algebra R A]
    (s : T.signature.SortType) (x : Fin (X.rank s) → A) : (identity X).app A s x = x := by
  funext j
  simp only [app, identity, Components.app, LinearGraph.identity_graph, Graph.app_identity]

/-- By (22.1), simp reduces the local composite to two successive applications on assignments. -/
@[simp] theorem app_comp (F : Hom X Y) (G : Hom Y Z)
    (A : Type u) [CommRing A] [Algebra R A] (s : T.signature.SortType)
    (x : Fin (X.rank s) → A) : (F.comp G).app A s x = G.app A s (F.app A s x) := by
  funext j
  simp only [app, comp, Components.app, LinearGraph.comp_graph, Graph.app_comp]

end Hom

/-- The local free polynomial category uses all primitive-preserving linear graphs. -/
instance modelTableCategory : Category (ModelTable R T) where
  Hom := Hom
  id := Hom.identity
  comp := Hom.comp
  id_comp f := Hom.ext_app fun A s x => by rw [Hom.app_comp, Hom.app_identity]
  comp_id f := Hom.ext_app fun A s x => by rw [Hom.app_comp, Hom.app_identity]
  assoc f g h := Hom.ext_app fun A s x => by simp only [Hom.app_comp]

/-- The assembly functor into the actual natural model category of Part 3. -/
def assembly (R : Type u) [CommRing R] (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    ModelTable R T ⥤ NaturalModels R T where
  obj := assemble
  map f := Hom.assemble f
  map_id _ := NaturalModels.hom_ext fun A _ _ => Hom.app_identity A
  map_comp f g := NaturalModels.hom_ext fun A _ _ => Hom.app_comp f g A

/-- Faithfulness follows from recovery of all the original graph observations. -/
theorem assembly_injective :
    Function.Injective ((assembly R T).map (X := X) (Y := Y)) :=
  (Hom.equiv X Y).injective

end

end SHIGURE.Reconstruction.Polynomial.ModelTable
