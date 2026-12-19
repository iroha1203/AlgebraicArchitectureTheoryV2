import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyProtocol
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyComp

/-!
# 構成14.10b　局所分裂モデルでの印の逆像

## Implementation notes

第4章の局所分裂を与える被覆と元のモデルを取り出し、
同じ表示で全ての担体における印の引き戻しを計算する。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {U : Over X} {W : Over Y} {H : Over Z}
    (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U)

/-- 局所分裂を与える各片で同一の表示が全ての担体の印の逆像を計算する。 -/
theorem charts {T : Theory.{u}} {A : SheafStructure T.signature (Scheme.zariskiTopology.over X)}
    (h : IsZariskiSplit T A) :
    ∃ cover : Scheme.OpenCover.{u,u} X, ∀ i : cover.I₀, ∃ N : Model T,
      ∃ e : restrictStructure (cover.f i) A ≅ constantStructure (cover.X i) N.obj,
        ∀ (s : T.signature.SortType) (L : Over (cover.X i)) (M : Over Y)
          (p : Y ⟶ cover.X i) (l : (Over.map p).obj M ⟶ L)
          (x : (sections L).obj ((restrictStructure (cover.f i) A).carrier s)),
          (sections M).map ((pull p).map (e.hom.onSort s))
            ((mark p l).app _ x) =
          (show LocallyConstant L.left (N.obj.carrier s) from (sections L).map
            (e.hom.onSort s) x).comap ⟨l.left,l.left.continuous⟩ := by
  obtain ⟨cover,hc⟩ := h
  refine ⟨cover,fun i => ?_⟩
  obtain ⟨N,⟨e⟩⟩ := hc i
  refine ⟨N,e,?_⟩
  intro s L M p l x
  exact (congrFun ((mark p l).naturality (e.hom.onSort s)) x).symm

/-- アフィンの環射に対して第4章の係数変更を実際に回復する。 -/
theorem affine {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)
    {σ : Signature.{u}}
    (A : SheafStructure σ (Scheme.zariskiTopology.over (Spec (CommRingCat.of R))))
    (s : σ.SortType) :
    (pull (Spec.map (CommRingCat.ofHom b))).obj (A.carrier s) =
      (changeCopyingCoefficients b A).carrier s := carrier _ _ _

end SHIGURE.Transport.Execution.Marked.Change.Copy
