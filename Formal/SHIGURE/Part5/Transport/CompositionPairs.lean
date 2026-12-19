import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-!
# 定理14.10　各段階を保持した合成

## Implementation notes

式(7.2) の二辺に元の許容記録を残す。中間対象の同定は独立の
データである。経路の表示で読むため、合成した意味射に新たな
証人を選び直す必要がない。比較は二つの記録の比較と同定の可換式である。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v i k u' v' i' k'
noncomputable section
namespace SHIGURE.Transport.Composition

variable {C : Type u} [Groupoid.{v} C] {A : Type i} [Category.{k} A]
    (Φ : C ⥤ ChangeGroupoid A)

/-- 合成可能な二記録とつなぎ目の同型。 -/
abbrev Pair := CategoricalPullback (Φ ⋙ target A) (Φ ⋙ source A)

/-- 中間の同定を挿入して得る意味射。 -/
def composite (x : Pair Φ) :
    (Φ.obj x.fst).of.left ⟶ (Φ.obj x.snd).of.right :=
  (Φ.obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫ (Φ.obj x.snd).of.hom

/-- 中間の同定も保存する二つの比較の貼り合わせ。 -/
theorem composite_square {x y : Pair Φ} (f : x ⟶ y) :
    (Φ.map f.fst).iso.hom.left ≫ composite Φ y =
      composite Φ x ≫ (Φ.map f.snd).iso.hom.right := by
  have h : (Φ.map f.fst).iso.hom.right ≫ y.iso.hom.iso.hom =
      x.iso.hom.iso.hom ≫ (Φ.map f.snd).iso.hom.left :=
    congrArg (fun t => (CoreHom.iso t).hom) f.w
  simp only [composite,Category.assoc]
  rw [Arrow.w_assoc, ← Category.assoc (Φ.map f.fst).iso.hom.right,
    h,Category.assoc,Arrow.w]

/-- 合成後の意味射とその全比較。 -/
def join : Pair Φ ⥤ ChangeGroupoid A :=
  Core.functorToCore
    { obj := fun x => Arrow.mk (composite Φ x)
      map := fun f => Arrow.homMk (Φ.map f.fst).iso.hom.left
        (Φ.map f.snd).iso.hom.right (composite_square Φ f)
      map_id := by intro; apply Arrow.hom_ext <;> simp
      map_comp := by intros; apply Arrow.hom_ext <;> simp }

/-- 構成8.8 の同型展開。二記録を証人として保持し、実際の合成射も表示する。 -/
abbrev Joined := IsoExpanded (join Φ)

/-- 経路族での合成関手。両段階を忘れず合成した意味射を返す。 -/
abbrev multiply : Pair Φ ⥤ Joined Φ := expandRecords (join Φ)

/-- 合成関手の表示する実際の射。 -/
theorem multiply_hom (x : Pair Φ) :
    ((multiply Φ).obj x).snd.of.hom =
      (Φ.obj x.fst).of.hom ≫ x.iso.hom.iso.hom ≫ (Φ.obj x.snd).of.hom := rfl

/-- 比較射は二つの成分をそのまま保持する。 -/
theorem multiply_map {x y : Pair Φ} (f : x ⟶ y) : ((multiply Φ).map f).fst = f := rfl

end SHIGURE.Transport.Composition
