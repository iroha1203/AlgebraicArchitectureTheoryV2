import Formal.SHIGURE.Part5.Transport.ProtocolBaseReading
import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions

/-!
# 構成14.10b　係数変更と許容される観測値

## Implementation notes

係数の族の値条件が部分関手であるという本文の条件を頂点ごとに使う。
観測値の積の写像を構成し、条件と原始読み取りの輸送を導く。
-/

open CategoryTheory
universe u v w m v' w' m' t z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {V : Type u} [Quiver.{u} V] {C : Type v} [Category.{w} C]
    {D : Type v} [Category.{w} D] {O : Paths V ⥤ C}
    {P : C ⥤ Type m} {Q : D ⥤ Type m}
    (F : C ⥤ D) (η : P ⟶ F ⋙ Q)

/-- 両端の同定は許容された意味射を送る関手と可換する。 -/
def endpoints (O : Paths V ⥤ C) :
    (reading F η O).admitted ⋙ meaning (O ⋙ F) Q ≅
      meaning O P ⋙ mapChanges (models F O) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    apply Core.hom_ext
    apply Arrow.hom_ext
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (one F η O).obj (step x) ⟶
        (one F η O).obj (step y) => t.left.hom.app i) (main_map F η f)
    · apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext i
      exact congrArg (fun t : (one F η O).obj (step x) ⟶
        (one F η O).obj (step y) => t.right.hom.app i) (main_map F η f))

variable (d : Probe O P) (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val))))

/-- 係数変更後も同じ頂点を指定する。 -/
def target (Q : D ⥤ Type m) (d : Probe O P)
    (r : ∀ i : d.J, Set (Q.obj (F.obj (O.obj i.val)))) : Probe (O ⋙ F) Q := ⟨d.J,r⟩

/-- 各成分での印と同じ作用による観測値の輸送。 -/
def values (x : d.Values) : (target F Q d r).Values := fun i => η.app _ (x i)

/-- 観測値の積で原始読み取りと係数変更が可換。 -/
theorem measure (x : Raw O P) :
    (target F Q d r).measure ((raw F η O).obj x) = values F η d r (d.measure x) :=
  funext fun i => value_send F η x.main i.val

/-- 部分関手の仮定は各観測位置だけに使う。 -/
theorem maps (hr : ∀ i : d.J, Set.MapsTo (η.app (O.obj i.val)) (d.region i) (r i)) :
    Set.MapsTo (values F η d r) d.condition (target F Q d r).condition :=
  fun _ h i => hr i (h i)

end SHIGURE.Transport.Execution.Marked.Change
