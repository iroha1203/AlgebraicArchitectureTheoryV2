import Formal.SHIGURE.Part4.HomologicalFoundations.GridTotal

/-! # Maps of the total complexes in Appendix C.1 -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K L N : Grid R} (f : K ⟶ L)

/-- The coordinate of a map of double complexes. -/
abbrev component (i j : ℕ) : K.cell i j →ₗ[R] L.cell i j := ((f.f i).f j).hom

/-- Naturality of the horizontal differential. -/
theorem component_h (i j : ℕ) (x : K.cell (i+1) j) :
    component f i j (K.h i j x) = L.h i j (component f (i+1) j x) := by
  have e := congrArg (fun g => HomologicalComplex.Hom.f g j) (f.comm (i+1) i).symm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- Naturality of the vertical differential. -/
theorem component_v (i j : ℕ) (x : K.cell i (j+1)) :
    component f i j (K.v i j x) = L.v i j (component f i (j+1) x) :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((f.f i).comm (j+1) j).symm) x

/-- Apply a map along the diagonal of degree n. -/
def onDiagonal (n : ℕ) : K.diagonal n →ₗ[R] L.diagonal n where
  toFun x := ⟨fun i j => component f i j (x.val i j),
    fun i j h => (congrArg (component f i j) (x.property i j h)).trans (map_zero _)⟩
  map_add' _ _ := Subtype.ext (funext fun i => funext fun j => map_add (component f i j) _ _)
  map_smul' _ _ := Subtype.ext (funext fun i => funext fun j => map_smul (component f i j) _ _)

/-- Components of the map of diagonals. -/
theorem onDiagonal_apply (n : ℕ) (x : K.diagonal n) (i j : ℕ) :
    (onDiagonal f n x).val i j = component f i j (x.val i j) := rfl

/-- Applying the map before or after the total differential gives the same value. -/
theorem onDiagonal_d (n : ℕ) (x : K.diagonal (n+1)) :
    L.differential n (onDiagonal f (n+1) x) = onDiagonal f n (K.differential n x) := by
  apply Subtype.ext
  funext i j
  simp only [differential_apply, onDiagonal_apply, map_add, map_smul, component_h, component_v]

/-- Induced map on the total complexes. -/
def totalMap : K.total ⟶ L.total :=
  ChainComplex.ofHom _ _ _ _ _ _ (fun n => ModuleCat.ofHom (onDiagonal f n))
    (fun n => ModuleCat.hom_ext (DFunLike.ext _ _ (onDiagonal_d f n)))

/-- Componentwise description of the induced morphism. -/
theorem totalMap_f (n : ℕ) : (totalMap f).f n = ModuleCat.ofHom (onDiagonal f n) := rfl

/-- Totalization preserves identity and composition component by component. -/
def totalFunctor (R : Type u) [CommRing R] : Grid R ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj := total
  map := totalMap
  map_id _ := by rfl
  map_comp _ _ := by rfl

end SHIGURE.Transitivity.Grid
