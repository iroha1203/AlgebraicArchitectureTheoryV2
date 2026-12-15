import Formal.SHIGURE.Part4.HomologicalFoundations.TowerSequence
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.LinearAlgebra.Pi

/-!
# Module diagrams and the inverse limit of a tower (Appendix C.4)

Implementation notes. The shift difference uses adjacent maps, so Mathlib's
`ofOpSequence` constructors extend exactly the squares required by `Tower.Hom`.
Keeping the vertices in `ModuleCat` makes the universal map linear over the
original ring. The underlying type diagram used for Mittag–Leffler comparisons
would only give a universal property for functions.
-/

noncomputable section

namespace SHIGURE.CountableTower.Tower

open CategoryTheory CategoryTheory.Limits Opposite

universe u v
variable {R : Type u} [CommRing R] {A B : Tower.{u,v} R}

/-- C.4, extend the adjacent linear maps to the entire inverse diagram. -/
def diagram (A : Tower.{u,v} R) : ℕᵒᵖ ⥤ ModuleCat.{v} R :=
  Functor.ofOpSequence (X := A.obj) (fun n => ModuleCat.ofHom (A.step n))

/-- Read the vertex of the C.4 diagram in the original tower. -/
@[simp] theorem diagram_obj (A : Tower.{u,v} R) (i : ℕᵒᵖ) :
    A.diagram.obj i = A.obj i.unop := rfl

/-- The adjacent arrow of the C.4 diagram recovers the input linear map. -/
@[simp] theorem diagram_step (A : Tower.{u,v} R) (n : ℕ) :
    A.diagram.map (homOfLE (n.le_add_right 1)).op = ModuleCat.ofHom (A.step n) :=
  Functor.ofOpSequence_map_homOfLE_succ (X := A.obj)
    (fun m => ModuleCat.ofHom (A.step m)) n

/-- The adjacent squares of a tower map suffice for naturality on the diagram. -/
def diagramMap (f : A ⟶ B) : A.diagram ⟶ B.diagram :=
  NatTrans.ofOpSequence (fun n => ModuleCat.ofHom (f.app n)) (by
    intro n
    rw [diagram_step, diagram_step]
    exact ModuleCat.hom_ext (LinearMap.ext (f.comm n)))

/-- C.4 diagram maps act by the original components at every vertex. -/
@[simp] theorem diagramMap_app (f : A ⟶ B) (i : ℕᵒᵖ) :
    (diagramMap f).app i = ModuleCat.ofHom (f.app i.unop) := rfl

/-- C.4, the comparison with module diagrams is functorial in the tower. -/
@[simps obj map]
def diagramFunctor : Tower.{u,v} R ⥤ (ℕᵒᵖ ⥤ ModuleCat.{v} R) where
  obj := diagram
  map := diagramMap
  map_id _ := NatTrans.ext (funext fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => rfl)

/-- C.4, recover the shift data from an arbitrary inverse diagram of modules. -/
@[simps obj step]
def ofDiagram (D : ℕᵒᵖ ⥤ ModuleCat.{v} R) : Tower.{u,v} R where
  obj n := D.obj (op n)
  step n := (D.map (homOfLE (n.le_add_right 1)).op).hom

/-- Restrict naturality to adjacent arrows to obtain a morphism of towers. -/
@[simps obj map]
def ofDiagramFunctor : (ℕᵒᵖ ⥤ ModuleCat.{v} R) ⥤ Tower.{u,v} R where
  obj := ofDiagram
  map f := ⟨fun n => (f.app (op n)).hom, fun n x =>
    ConcreteCategory.congr_hom (f.naturality (homOfLE (n.le_add_right 1)).op) x⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two presentations have the same adjacent linear maps, giving the unit. -/
def towerUnit (A : Tower.{u,v} R) : A ≅ ofDiagram A.diagram where
  hom := ⟨fun _ => LinearMap.id, fun n x =>
    ConcreteCategory.congr_hom (A.diagram_step n).symm x⟩
  inv := ⟨fun _ => LinearMap.id, fun n x =>
    ConcreteCategory.congr_hom (A.diagram_step n) x⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- C.4, the identity at every vertex compares the reconstructed diagram
with the given one. Naturality for composites follows from adjacent squares. -/
def diagramCounit (D : ℕᵒᵖ ⥤ ModuleCat.{v} R) : (ofDiagram D).diagram ≅ D where
  hom := NatTrans.ofOpSequence (fun n => 𝟙 (D.obj (op n))) (by
    intro n
    simp only [diagram_step, ofDiagram_step, ModuleCat.ofHom_hom]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  inv := NatTrans.ofOpSequence (fun n => 𝟙 (D.obj (op n))) (by
    intro n
    simp only [diagram_step, ofDiagram_step, ModuleCat.ofHom_hom]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  hom_inv_id := NatTrans.ext (funext fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun _ => rfl)

/-- C.4, adjacent-map towers and all countable inverse diagrams of modules
are equivalent categories, with no condition on the transition maps. -/
@[simps functor inverse]
def diagramEquivalence (R : Type u) [CommRing R] :
    Tower.{u,v} R ≌ (ℕᵒᵖ ⥤ ModuleCat.{v} R) where
  functor := diagramFunctor
  inverse := ofDiagramFunctor
  unitIso := NatIso.ofComponents towerUnit (fun _ => rfl)
  counitIso := NatIso.ofComponents diagramCounit (fun _ => NatTrans.ext (funext fun _ => rfl))
  functor_unitIso_comp _ := NatTrans.ext (funext fun _ => rfl)

/-- C.4, the coordinates of a family in the kernel give a cone.
Compatibility is precisely the equation defining the kernel. -/
def limCone (A : Tower.{u,v} R) : Cone A.diagram where
  pt := limFunctor.obj A
  π := NatTrans.ofOpSequence
    (fun n => ModuleCat.ofHom ((LinearMap.proj (φ := fun i => A.obj i) n).comp A.L.subtype))
    (by
      intro n
      rw [diagram_step]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change A.L at x
      exact (mem_limit_iff A.step x.val).mp x.property n)

/-- C.4, projection from the limit cone evaluates the compatible family. -/
@[simp] theorem limCone_π_apply (A : Tower.{u,v} R) (i : ℕᵒᵖ) (x : A.L) :
    (A.limCone.π.app i) x = x.val i.unop := rfl

/-- Assemble the linear maps of any cone into a family in the C.4 kernel. -/
def limLift (s : Cone A.diagram) : s.pt →ₗ[R] A.L :=
  LinearMap.codRestrict A.L
    (LinearMap.pi (φ := fun i => A.obj i) (fun n => (s.π.app (op n)).hom)) (by
      intro x
      refine (mem_limit_iff (M := fun i => A.obj i) A.step
        (fun i => (s.π.app (op i)).hom x)).mpr ?_
      intro n
      have h := s.w (homOfLE (n.le_add_right 1)).op
      rw [diagram_step] at h
      exact ConcreteCategory.congr_hom h.symm x)

/-- C.4, the kernel of the shift difference is the categorical inverse limit
in modules. The cone equations determine every coordinate of the lift. -/
def limConeIsLimit (A : Tower.{u,v} R) : IsLimit A.limCone where
  lift s := ModuleCat.ofHom (limLift s)
  fac _ _ := rfl
  uniq s m h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    exact ConcreteCategory.congr_hom (h (op n)) x

/-- The kernel map of C.4 agrees with the map induced by the limit property
for every morphism of towers. -/
theorem limFunctor_map_eq (f : A ⟶ B) :
    limFunctor.map f = B.limConeIsLimit.map A.limCone (diagramMap f) :=
  B.limConeIsLimit.uniq ((Cones.postcompose (diagramMap f)).obj A.limCone) _
    (fun _ => rfl)

end SHIGURE.CountableTower.Tower
