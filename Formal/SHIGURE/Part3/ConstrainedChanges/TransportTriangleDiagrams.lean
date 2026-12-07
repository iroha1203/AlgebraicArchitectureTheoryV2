import Formal.SHIGURE.Part3.ConstrainedChanges.StateTransport
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # All transport triangles as genuine three-vertex diagrams

Construction 8.17 is connected to the ordinary diagram category used by
Definition 8.11. The shape is mathlib's ordered category `Fin 3`, with vertices
D, X₁, X₀ in that order. Its long arrow is the domain inclusion, its first
edge is the arbitrary lift, and its second edge is the semantic map.
Every natural transformation retains the three comparison components.
-/

universe u v

noncomputable section

namespace SHIGURE.ConstrainedChanges.TransportDiagrams

open CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Read all three edges of a genuine `Fin 3` diagram as a transport triangle. -/
@[simps] def toTriangle : ComposableArrows C 2 ⥤ TransportTriangle C where
  obj F :=
    { domain := F.obj' 0
      old := F.obj' 2
      new := F.obj' 1
      inclusion := F.map' 0 2
      semantic := F.map' 1 2
      transport := ⟨F.map' 0 1, (F.map'_comp 0 1 2).symm⟩ }
  map f :=
    { domain := f.app 0
      old := f.app 2
      new := f.app 1
      semantic_comm := (ComposableArrows.naturality' f 1 2).symm
      inclusion_comm := (ComposableArrows.naturality' f 0 2).symm
      transport_comm := (ComposableArrows.naturality' f 0 1).symm }
  map_id _ := TransportTriangleHom.ext rfl rfl rfl
  map_comp _ _ := TransportTriangleHom.ext rfl rfl rfl

/-- The inverse uses mathlib's composable-arrow constructor rather than a new shape. -/
def toDiagram : TransportTriangle C ⥤ ComposableArrows C 2 where
  obj x := ComposableArrows.mk₂ x.transport.map x.semantic
  map f := ComposableArrows.homMk₂ f.domain f.new f.old
    f.transport_comm.symm f.semantic_comm.symm
  map_id _ := ComposableArrows.hom_ext₂ rfl rfl rfl
  map_comp _ _ := ComposableArrows.hom_ext₂ rfl rfl rfl

/-- Reconstructing a diagram uses the identity at every original vertex. -/
private def diagramUnit : 𝟭 (ComposableArrows C 2) ≅ toTriangle ⋙ toDiagram :=
  NatIso.ofComponents (fun F => ComposableArrows.isoMk₂ (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)) (by
      intro F G f
      apply ComposableArrows.hom_ext₂ <;>
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ <;>
        simp only [Category.comp_id, Category.id_comp] <;> rfl)


/-- Reconstructing a triangle recovers its written inclusion using its triangle equation. -/
private def triangleCounit : toDiagram ⋙ toTriangle ≅ 𝟭 (TransportTriangle C) :=
  NatIso.ofComponents (fun x =>
    { hom :=
        { domain := 𝟙 _
          old := 𝟙 _
          new := 𝟙 _
          semantic_comm := by simp only [Category.id_comp, Category.comp_id]; rfl
          inclusion_comm := by
            simp only [Category.id_comp, Category.comp_id]
            exact x.transport.comm.symm
          transport_comm := by simp only [Category.id_comp, Category.comp_id]; rfl }
      inv :=
        { domain := 𝟙 _
          old := 𝟙 _
          new := 𝟙 _
          semantic_comm := by simp only [Category.id_comp, Category.comp_id]; rfl
          inclusion_comm := by
            simp only [Category.id_comp, Category.comp_id]
            exact x.transport.comm
          transport_comm := by simp only [Category.id_comp, Category.comp_id]; rfl }
      hom_inv_id := by apply TransportTriangleHom.ext <;> exact Category.id_comp _
      inv_hom_id := by apply TransportTriangleHom.ext <;> exact Category.id_comp _ }) (by
      intro x y f
      apply TransportTriangleHom.ext <;>
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ <;>
        simp only [Category.id_comp, Category.comp_id] <;> rfl)

/-- All triangles and all natural comparisons are equivalent to actual diagrams. -/
def equivalence : ComposableArrows C 2 ≌ TransportTriangle C where
  functor := toTriangle
  inverse := toDiagram
  unitIso := diagramUnit
  counitIso := triangleCounit
  functor_unitIso_comp _ := by
    apply TransportTriangleHom.ext <;> exact Category.id_comp _

/-- Passing to cores retains every invertible triple of comparison maps. -/
def groupoidEquivalence : Core (ComposableArrows C 2) ≌ TransportGroupoid C :=
  equivalence.core

/-- The subset-domain condition is exactly monicity of the diagram's long edge. -/
theorem diagram_subobject_iff (F : ComposableArrows C 2) :
    ((toTriangle (C := C)).obj F).IsSubobject ↔ Mono (F.map' 0 2) := Iff.rfl

/-- The given lift and semantic map are the two original consecutive edges. -/
theorem diagram_transport_map (x : TransportTriangle C) :
    ((toDiagram (C := C)).obj x).map' 0 1 = x.transport.map := rfl

/-- The long edge agrees with the original inclusion, rather than only its image. -/
theorem diagram_inclusion (x : TransportTriangle C) :
    ((toDiagram (C := C)).obj x).map' 0 2 = x.inclusion := x.transport.comm

end SHIGURE.ConstrainedChanges.TransportDiagrams
