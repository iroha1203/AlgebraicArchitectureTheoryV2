import Formal.SHIGURE.Part5.Diagnostics.ImagePoint
import Formal.SHIGURE.Part5.Diagnostics.ImagePhi
import Formal.SHIGURE.Part5.Diagnostics.ImageGamma
import Formal.SHIGURE.Part5.Diagnostics.ImageComponent

/-!
# 構成16.5　三角形の持ち上げ

## Implementation notes

例16.7 の一点上に元の三頂点と三辺がそのまま残る。頂点を代表とする成分の等式を二辺に沿って確かめる。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の粗頂点上の三角形。 -/
abbrev fiber := phi collapse compatible ()

/-- 例16.7 の三辺は元と同じ向きである。 -/
theorem fiber_ends (a : fiber.E) :
    vertices (fiber.s a) = a.val ∧ vertices (fiber.t a) = (show Fin 3 from a.val) + 1 := ⟨rfl,rfl⟩

/-- 例16.7 の一点の上の持ち上げ成分は非空。 -/
def center : Component fiber := part fiber ⟨(0 : Fin 3), rfl⟩

/-- 例16.7 の三辺のうち二辺で全頂点がつながる。 -/
theorem fiber_connected (a : Component fiber) : a = center := by
  obtain ⟨⟨v,_⟩,rfl⟩ := part_surjective fiber a
  have x : part fiber ⟨(0 : Fin 3),rfl⟩ = part fiber ⟨(1 : Fin 3),rfl⟩ := part_edge fiber ⟨(0 : Fin 3),rfl,rfl⟩
  have y : part fiber ⟨(1 : Fin 3),rfl⟩ = part fiber ⟨(2 : Fin 3),rfl⟩ := part_edge fiber ⟨(1 : Fin 3),rfl,rfl⟩
  change Fin 3 at v
  fin_cases v
  · rfl
  · exact x.symm
  · exact (x.trans y).symm

end Point

end SHIGURE.Diagnostic.Image
