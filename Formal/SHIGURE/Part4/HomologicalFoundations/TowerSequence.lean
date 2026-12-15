import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Maps of towers and their induced maps in degrees zero and one (C.4)

Implementation notes. Bundling the modules at the vertices keeps scalar and
carrier universes independent. Only adjacent maps are stored. The underlying
linear operations on kernels and quotients compute on representatives, as
needed for the connecting map in Proposition 13.7.
-/

noncomputable section
namespace SHIGURE.CountableTower

open CategoryTheory
universe u v

/-- The input tower of C.4 in bundled modules. -/
structure Tower (R : Type u) [CommRing R] where
  /-- The module at each stage. -/
  obj : ℕ → ModuleCat.{v} R
  /-- The given transition maps. -/
  step : ∀ n, obj (n+1) →ₗ[R] obj n

namespace Tower

variable {R : Type u} [CommRing R] {A B C : Tower.{u,v} R}

/-- A morphism of towers, with the adjacent squares of C.4. -/
@[ext] structure Hom (A B : Tower.{u,v} R) where
  /-- Stagewise linear components. -/
  app : ∀ n, A.obj n →ₗ[R] B.obj n
  /-- The adjacent squares commute. -/
  comm : ∀ n x, app n (A.step n x) = B.step n (app (n+1) x)

/-- The category of C.4 towers uses componentwise identities and composition. -/
instance : Category (Tower.{u,v} R) where
  Hom := Hom
  id A := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩
  comp f g := ⟨fun n => (g.app n).comp (f.app n), fun n x => by
    simp only [LinearMap.comp_apply, f.comm, g.comm]⟩
  id_comp _ := by rfl
  comp_id _ := by rfl
  assoc _ _ _ := by rfl

/-- C.4, the product on which the shift acts. -/
abbrev Sections (A : Tower.{u,v} R) := ∀ n, A.obj n

/-- C.4, kernel at a bundled tower. -/
abbrev L (A : Tower.{u,v} R) := Limit (M := fun n => A.obj n) A.step

/-- C.4, cokernel at a bundled tower. -/
abbrev L1 (A : Tower.{u,v} R) := LimOne (M := fun n => A.obj n) A.step

/-- C.4, vertical differential in the snake diagram. -/
abbrev phi (A : Tower.{u,v} R) := shiftDifference (M := fun n => A.obj n) A.step

/-- C.4, the induced map on the entire product. -/
def prodMap (f : A ⟶ B) : A.Sections →ₗ[R] B.Sections where
  toFun x n := f.app n (x n)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

/-- C.4, the vertical squares commute by linearity and compatibility. -/
theorem prodMap_phi (f : A ⟶ B) :
    (prodMap f).comp A.phi = B.phi.comp (prodMap f) := by
  ext x n
  change f.app n (x n - _) = f.app n (x n) - _
  rw [map_sub, f.comm]
  rfl

/-- C.4, restrict the product map to compatible families. -/
def mapL (f : A ⟶ B) : A.L →ₗ[R] B.L :=
  (prodMap f).restrict fun x hx => by
    change A.phi x = 0 at hx
    change B.phi (prodMap f x) = 0
    rw [← LinearMap.comp_apply, ← prodMap_phi, LinearMap.comp_apply, hx, map_zero]

/-- C.4, descend the product map to obstruction classes. -/
def mapL1 (f : A ⟶ B) : A.L1 →ₗ[R] B.L1 :=
  Submodule.mapQ _ _ (prodMap f) fun _ ⟨x, hx⟩ =>
    ⟨prodMap f x, (DFunLike.congr_fun (prodMap_phi f) x).symm.trans (congrArg (prodMap f) hx)⟩


/-- C.4, the induced map on kernels does not change the coordinate formula. -/
@[simp] theorem mapL_apply (f : A ⟶ B) (x : A.L) (n : ℕ) :
    (mapL f x).val n = f.app n (x.val n) := rfl

/-- C.4, the induced map on classes acts on representatives componentwise. -/
@[simp] theorem mapL1_mk (f : A ⟶ B) (x : A.Sections) :
    mapL1 f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (prodMap f x) := rfl

/-- C.4, exactness of the two rows of the snake diagram. -/
theorem prodMap_exact {f : A ⟶ B} {g : B ⟶ C}
    (h : ∀ n, Function.Exact (f.app n) (g.app n)) :
    Function.Exact (prodMap f) (prodMap g) := by
  intro y
  constructor
  · intro hy
    choose x hx using fun n => (h n (y n)).mp (congrFun hy n)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    exact funext fun n => (h n _).mpr ⟨x n, rfl⟩

/-- C.4, the product of injections is injective. -/
theorem prodMap_injective {f : A ⟶ B} (h : ∀ n, Function.Injective (f.app n)) :
    Function.Injective (prodMap f) :=
  fun _ _ e => funext fun n => h n (congrFun e n)

/-- C.4, choose a lift at each stage to lift a product element. -/
theorem prodMap_surjective {f : A ⟶ B} (h : ∀ n, Function.Surjective (f.app n)) :
    Function.Surjective (prodMap f) := by
  intro y
  choose x hx using fun n => h n (y n)
  exact ⟨x, funext hx⟩

/-- C.4, the kernel functor retains the first injection of a short exact sequence. -/
theorem mapL_injective {f : A ⟶ B} (h : ∀ n, Function.Injective (f.app n)) :
    Function.Injective (mapL f) :=
  fun _ _ e => Subtype.ext (prodMap_injective h (congrArg Subtype.val e))

/-- C.4, the cokernel functor retains the final surjection. -/
theorem mapL1_surjective {f : A ⟶ B} (h : ∀ n, Function.Surjective (f.app n)) :
    Function.Surjective (mapL1 f) := by
  intro y
  obtain ⟨v, rfl⟩ := (LinearMap.range B.phi).mkQ_surjective y
  obtain ⟨u, rfl⟩ := prodMap_surjective h v
  exact ⟨Submodule.Quotient.mk u, rfl⟩


variable (f : A ⟶ B) (g : B ⟶ C)
  (hf : ∀ n, Function.Injective (f.app n))
  (hg : ∀ n, Function.Surjective (g.app n))
  (he : ∀ n, Function.Exact (f.app n) (g.app n))

/-- C.4, the connecting map of the two product rows, with the sign of Φ. -/
def connecting : C.L →ₗ[R] A.L1 :=
  SnakeLemma.δ' A.phi B.phi C.phi (prodMap f) (prodMap g) (prodMap_exact he)
    _ _ (prodMap_exact he) (prodMap_phi f) (prodMap_phi g)
    _ (LinearMap.exact_subtype_ker_map C.phi) _ (LinearMap.exact_map_mkQ_range A.phi)
    (prodMap_surjective hg) (prodMap_injective hf)

/-- C.4, any lift to the middle product computes the connecting class.
This determines the sign for the comparison in Proposition 13.7. -/
theorem connecting_eq (x : C.L) (y : B.Sections) (hy : prodMap g y = x.val)
    (z : A.Sections) (hz : prodMap f z = B.phi y) :
    connecting f g hf hg he x = Submodule.Quotient.mk z :=
  SnakeLemma.δ'_eq A.phi B.phi C.phi (prodMap f) (prodMap g) (prodMap_exact he)
    _ _ (prodMap_exact he) (prodMap_phi f) (prodMap_phi g)
    _ (LinearMap.exact_subtype_ker_map C.phi) _ (LinearMap.exact_map_mkQ_range A.phi)
    (prodMap_surjective hg) (prodMap_injective hf) x y hy z hz

/-- C.4, exactness at the last kernel in the six-term sequence. -/
theorem exact_mapL_connecting :
    Function.Exact (mapL g) (connecting f g hf hg he) :=
  SnakeLemma.exact_δ'_right A.phi B.phi C.phi (prodMap f) (prodMap g) (prodMap_exact he)
    _ _ (prodMap_exact he) (prodMap_phi f) (prodMap_phi g)
    _ (LinearMap.exact_subtype_ker_map B.phi) _ (LinearMap.exact_subtype_ker_map C.phi)
    _ (LinearMap.exact_map_mkQ_range A.phi) (prodMap_surjective hg) (prodMap_injective hf)
    (mapL g) rfl (LinearMap.ker C.phi).subtype_injective

/-- C.4, exactness at the first cokernel in the six-term sequence. -/
theorem exact_connecting_mapL1 :
    Function.Exact (connecting f g hf hg he) (mapL1 f) :=
  SnakeLemma.exact_δ'_left A.phi B.phi C.phi (prodMap f) (prodMap g) (prodMap_exact he)
    _ _ (prodMap_exact he) (prodMap_phi f) (prodMap_phi g)
    _ (LinearMap.exact_subtype_ker_map C.phi) _ (LinearMap.exact_map_mkQ_range A.phi)
    _ (LinearMap.exact_map_mkQ_range B.phi) (prodMap_surjective hg) (prodMap_injective hf)
    (mapL1 f) rfl (LinearMap.range A.phi).mkQ_surjective

include hf he in
/-- C.4, exactness at the middle kernel by reflection along the first injection. -/
theorem exact_mapL : Function.Exact (mapL f) (mapL g) := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (prodMap_exact he y.val).mp (congrArg Subtype.val hy)
    have h : A.phi x = 0 := by
      apply prodMap_injective hf
      rw [← LinearMap.comp_apply, prodMap_phi, LinearMap.comp_apply, hx, map_zero]
      exact y.property
    exact ⟨⟨x, h⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((prodMap_exact he _).mpr ⟨x.val, rfl⟩)

include hg he in
/-- C.4, exactness at the middle cokernel by lifting a correction. -/
theorem exact_mapL1 : Function.Exact (mapL1 f) (mapL1 g) := by
  intro y
  obtain ⟨v, rfl⟩ := (LinearMap.range B.phi).mkQ_surjective y
  change mapL1 g (Submodule.Quotient.mk v) = 0 ↔ _
  rw [mapL1_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := prodMap_surjective hg w
    have hv : prodMap g (v - B.phi u) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, prodMap_phi, LinearMap.comp_apply, hw, sub_self]
    obtain ⟨x, hx⟩ := (prodMap_exact he _).mp hv
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    rw [mapL1_mk, hx]
    change (LinearMap.range B.phi).mkQ (v - B.phi u) = _
    rw [map_sub, sub_eq_self]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨u, rfl⟩
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := (LinearMap.range A.phi).mkQ_surjective x
    have hd : prodMap f u - v ∈ LinearMap.range B.phi :=
      (Submodule.Quotient.eq _).mp hx
    obtain ⟨w, hw⟩ := hd
    refine ⟨-prodMap g w, ?_⟩
    rw [map_neg, ← LinearMap.comp_apply, ← prodMap_phi, LinearMap.comp_apply, hw, map_sub,
      (prodMap_exact he _).mpr ⟨u, rfl⟩, zero_sub, neg_neg]


/-- A short exact sequence of towers in C.4. The three tests are on each stage
of the input sequence, independently of the two limit functors. -/
structure SES (A B C : Tower.{u,v} R) where
  /-- First map of the sequence. -/
  i : A ⟶ B
  /-- Second map of the sequence. -/
  p : B ⟶ C
  /-- Injective at each stage. -/
  mono : ∀ n, Function.Injective (i.app n)
  /-- Surjective at each stage. -/
  epi : ∀ n, Function.Surjective (p.app n)
  /-- Exact in the middle at each stage. -/
  exact : ∀ n, Function.Exact (i.app n) (p.app n)

/-- C.4, connecting map for an input sequence. -/
abbrev SES.delta (s : SES A B C) := connecting s.i s.p s.mono s.epi s.exact

/-- C.4, the two-term sequence of derived limits starts with the kernel functor. -/
def limFunctor : Tower.{u,v} R ⥤ ModuleCat.{v} R where
  obj X := ModuleCat.of R X.L
  map f := ModuleCat.ofHom (mapL f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- C.4, the degree-one functor acts on classes of product elements. -/
def limOneFunctor : Tower.{u,v} R ⥤ ModuleCat.{v} R where
  obj X := ModuleCat.of R X.L1
  map f := ModuleCat.ofHom (mapL1 f)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := (LinearMap.range X.phi).mkQ_surjective y
    rfl
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := (LinearMap.range X.phi).mkQ_surjective y
    rfl

/-- C.4, the naturality square for connecting maps, evaluated using the
same lift in the source and its image in the target. -/
theorem SES.delta_natural {A' B' C' : Tower.{u,v} R} (s : SES A B C) (t : SES A' B' C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (hi : s.i ≫ b = a ≫ t.i) (hp : s.p ≫ c = b ≫ t.p) (x : C.L) :
    mapL1 a (s.delta x) = t.delta (mapL c x) := by
  obtain ⟨y, hy⟩ := prodMap_surjective s.epi x.val
  have h : prodMap s.p (B.phi y) = 0 := by
    rw [← LinearMap.comp_apply, prodMap_phi, LinearMap.comp_apply, hy]
    exact x.property
  obtain ⟨z, hz⟩ := (prodMap_exact s.exact _).mp h
  rw [SES.delta, connecting_eq _ _ _ _ _ x y hy z hz, mapL1_mk]
  symm
  apply connecting_eq _ _ _ _ _ _ (prodMap b y)
  · change prodMap (b ≫ t.p) y = prodMap c x.val
    rw [← hp, ← hy]
    rfl
  · change prodMap (a ≫ t.i) z = _
    rw [← hi]
    change prodMap b (prodMap s.i z) = _
    rw [hz, ← LinearMap.comp_apply, prodMap_phi]
    rfl

end Tower
end SHIGURE.CountableTower
