import Formal.SHIGURE.Part5.Transport.CompositionExecution
import Formal.SHIGURE.Part5.Transport.CompositionComparison

/-!
# 定理14.10　比較射から語代入と状態写像を取り出す

## Implementation notes

各段階の意味射の間に中間同定の翻訳と状態写像を挿入する。
合成記録の比較を語と状態へ射影する際は、始点と終点の輸送に
伴う型の違いを残して比較する。
-/

open CategoryTheory SHIGURE.SemanticChanges
universe u v i k u' i' k'
noncomputable section
namespace SHIGURE.Transport.Composition
namespace Machine

/-- 意味射に含まれる翻訳と状態写像。 -/
abbrev sim {X Y : Machine.{u}} (f : X ⟶ Y) : Simulation X Y := f

variable {C : Type i} [Groupoid.{k} C] (Φ : C ⥤ ChangeGroupoid Machine.{u})

/-- 経路族の合成で語を順に代入する。 -/
theorem path_word (x : Pair Φ) {s t : (Φ.obj x.fst).of.left.sort} (q : Quiver.Path s t) :
    (sim ((multiply Φ).obj x).snd.of.hom).translation.word q =
      (sim (Φ.obj x.snd).of.hom).translation.word
        ((sim x.iso.hom.iso.hom).translation.word
          ((sim (Φ.obj x.fst).of.hom).translation.word q)) := by
  let f := (sim (Φ.obj x.fst).of.hom).translation
  let g := (sim (Φ.obj x.snd).of.hom).translation
  let h := (sim x.iso.hom.iso.hom).translation
  exact (f.comp_word (h.comp g) q).trans (h.comp_word g _)

/-- 同じ合成記録の状態成分は第7章の状態写像の合成。 -/
theorem path_state (x : Pair Φ) :
    (sim ((multiply Φ).obj x).snd.of.hom).state =
      (sim (Φ.obj x.fst).of.hom).state.comp
        ((sim x.iso.hom.iso.hom).state.comp (sim (Φ.obj x.snd).of.hom).state) := rfl

variable {A : Type u'} [Category.{v} A] {D : Type i'} [Groupoid.{k'} D]
    {P : C ⥤ ChangeGroupoid A} {Q : D ⥤ ChangeGroupoid Machine.{u}}
    (L : C ⥤ D) (F : A ⥤ Machine.{u}) (κ : L ⋙ Q ≅ P ⋙ mapChanges F)

/-- 合成後の比較の実際の意味射に対する可換式。 -/
theorem routes (x : Pair P) :
    let c := ((comparison L F κ).hom.app x).snd.iso.hom
    c.left ≫ composite Q ((both L F κ).obj x) = F.map (composite P x) ≫ c.right :=
  ((comparison L F κ).hom.app x).snd.iso.hom.w

/-- 上の比較の全ての語と状態写像への射影。 -/
theorem projected (x : Pair P) :
    let c := ((comparison L F κ).hom.app x).snd.iso.hom
    let l := sim (c.left ≫ composite Q ((both L F κ).obj x))
    let r := sim (F.map (composite P x) ≫ c.right)
    (∀ {s t} (q : Quiver.Path s t), HEq (l.translation.word q) (r.translation.word q)) ∧
      HEq l.state r.state := by
  have same {X Y : Machine.{u}} {f g : Simulation X Y} (e : f = g) :
      (∀ {s t} (q : Quiver.Path s t), HEq (f.translation.word q) (g.translation.word q)) ∧
        HEq f.state g.state := by
    subst g
    exact ⟨fun _ => HEq.rfl,HEq.rfl⟩
  exact same (congrArg sim (routes L F κ x))

end Machine
end SHIGURE.Transport.Composition
