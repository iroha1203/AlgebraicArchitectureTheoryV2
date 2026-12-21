import Formal.SHIGURE.Part7.LocalReconstruction.LocalMaps
import Formal.SHIGURE.Part1.PullbackComparison
import Mathlib.CategoryTheory.Category.Cat

/-! # The native reconstruction isomorphism (Theorem 22.2)

## Implementation notes

The carriers on both sides are literally the same. Transport of an arrow
along either object round trip therefore acts identically on each element.
This permits strict inverse functors, and hence the Hom equivalence with
fixed endpoints without arbitrary choices of representative or witnesses.
-/

universe u

namespace SHIGURE.Reconstruction.LocalModel

open CategoryTheory

variable {T : Theory.{u}} {A B : Model T}

/-- Each finite graph restricts the original comparison map, including on undefined inputs. -/
def readHom (f : A ⟶ B) : read A ⟶ read B :=
  let h : (MapTable.read f.hom.onSort).apply = f.hom.onSort :=
    (MapTable.equiv _ _).left_inv _
  show Hom (read A) (read B) from
  { table := MapTable.read f.hom.onSort
    operation := by
      intro o x y hy
      rw [h]
      exact (Primitive.graph_read _ _ _ _).mpr
        (f.hom.map_graph o x y ((Primitive.graph_read _ _ _ _).mp hy))
    relation := by
      intro r x hx
      rw [h]
      exact f.hom.relation_mem r x hx
    domain := by
      intro p x hx
      rw [h]
      exact f.hom.partial_mem p x hx }

/-- The unique output of the read graph is the original map at each sort. -/
@[simp] theorem readHom_apply (f : A ⟶ B) (s x) :
    (readHom f).table.apply s x = f.hom.onSort s x := MapTable.apply_read _ _ _

/-- Construction 22.1. Reading all primitive tables and all comparison graphs. -/
def reading (T : Theory.{u}) : Model T ⥤ LocalModel T where
  obj := read
  map := readHom
  map_id A := hom_ext fun s x => by rw [readHom_apply, Model.id_apply, id_apply]
  map_comp f g := hom_ext fun s x => by
    rw [readHom_apply, Model.comp_apply, comp_apply, readHom_apply, readHom_apply]

/-- Theorem 22.2. Each model and each native comparison map is recovered exactly. -/
theorem reading_assembly (T : Theory.{u}) : reading T ⋙ assembly T = 𝟭 _ := by
  refine CategoryTheory.Functor.ext assemble_read ?_
  intro A B f
  apply Model.hom_ext
  intro s x
  rw [Model.comp_apply, Model.comp_apply, Model.eqToHom_apply, Model.eqToHom_apply]
  exact readHom_apply f s x

/-- Theorem 22.2. Each local object and every entry of each comparison graph is recovered. -/
theorem assembly_reading (T : Theory.{u}) : assembly T ⋙ reading T = 𝟭 _ := by
  refine CategoryTheory.Functor.ext read_assemble ?_
  intro a b f
  apply hom_ext
  intro s x
  rw [comp_apply, comp_apply, eqToHom_apply, eqToHom_apply]
  exact readHom_apply (assembleHom f) s x

/-- Theorem 22.2 as an isomorphism of categories, allowing arbitrary noninvertible arrows. -/
noncomputable def modelIso (T : Theory.{u}) : Cat.of (Model T) ≅ Cat.of (LocalModel T) where
  hom := (reading T).toCatHom
  inv := (assembly T).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (reading_assembly T)
  inv_hom_id := congrArg Functor.toCatHom (assembly_reading T)

/-- Equation (22.2). Both objects are fixed before taking the Hom bijection. -/
noncomputable def homEquiv (A B : Model T) : (A ⟶ B) ≃ (read A ⟶ read B) :=
  (Cat.equivOfIso (modelIso T)).fullyFaithfulFunctor.homEquiv

/-- On every arrow the Hom bijection is given by precisely the graph from Construction 22.1. -/
theorem homEquiv_apply (f : A ⟶ B) : homEquiv A B f = readHom f := rfl

/-- Separation does not require injectivity of either arrow on carriers. -/
theorem separation : Function.Injective (@readHom T A B) := (homEquiv A B).injective

/-- Every local arrow between the two readings extends to exactly one native arrow. -/
theorem extension (h : read A ⟶ read B) : ∃! f : A ⟶ B, readHom f = h :=
  ⟨(homEquiv A B).symm h, (homEquiv A B).apply_symm_apply h,
    fun _ e => (homEquiv A B).injective (e.trans ((homEquiv A B).apply_symm_apply h).symm)⟩

/-- No choice of witnesses enlarges the fiber of the reading on objects. -/
theorem unique_model (a : LocalModel T) : ∃! A : Model T, read A = a :=
  ⟨a.assemble, a.read_assemble, fun A h => (assemble_read A).symm.trans (congrArg assemble h)⟩

end SHIGURE.Reconstruction.LocalModel
