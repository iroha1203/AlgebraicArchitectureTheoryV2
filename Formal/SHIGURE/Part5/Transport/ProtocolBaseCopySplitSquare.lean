import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplitSolutions

/-!
# 構成14.10b　複製解族での交換同型

## Implementation notes

上段と左辺でそれぞれ分裂の保存を用い、二経路の間の自然同型を
充満部分圏で取る。切断の貼り合わせに用いる全比較もそのまま残る。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}}
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ ZariskiSheaf X}
    {U : Over X} {W : Over Y}
variable (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U) (j : L ⥤q V)
    (d : Probe O (sections U)) (r : ∀ i : d.J, Set ((sections W).obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : d.J, Set.MapsTo ((mark f g).app (O.obj i.val)) (d.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Over O))

/-- 全ての比較を残す充満部分圏で自然同型を取る。 -/
def fullIso {A D : Type*} [Category A] [Category D] {t : ObjectProperty D}
    (H K : A ⥤ t.FullSubcategory) (e : H ⋙ t.ι ≅ K ⋙ t.ι) : H ≅ K :=
  NatIso.ofComponents (fun x => ObjectProperty.isoMk _ (e.app x))
    (fun h => ObjectProperty.hom_ext _ (e.hom.naturality h))

/-- 複製解族で辺を先に忘れる経路。 -/
def keepPull :
    (onCopies d p a).FullSubcategory ⥤
      (onCopies ((target (pull f) (sections W) d r).keep j) p
        ((select j (O ⋙ pull f)).core.obj ((models (pull f) O).core.obj a))).FullSubcategory :=
  keepSolutions j d p a ⋙
    pullSolutions f g (d.keep j) (regions (pull f) j d r)
      (regions_map (pull f) (mark f g) j d r hr) p ((select j O).core.obj a)

/-- 複製解族で係数を先に変更する経路。 -/
def pullKeep :
    (onCopies d p a).FullSubcategory ⥤
      (onCopies ((target (pull f) (sections W) d r).keep j) p
        ((select j (O ⋙ pull f)).core.obj ((models (pull f) O).core.obj a))).FullSubcategory :=
  pullSolutions f g d r hr p a ⋙
    keepSolutions j (target (pull f) (sections W) d r) p ((models (pull f) O).core.obj a)

/-- 局所分裂する解の両経路の自然同型。 -/
def splitSolutionIso :
    keepPull f g j d r hr p a ≅ pullKeep f g j d r hr p a :=
  fullIso _ _ (Functor.isoWhiskerLeft (onCopies d p a).ι (solutionIso f g j d r hr p a))

end SHIGURE.Transport.Execution.Marked.Change.Copy
