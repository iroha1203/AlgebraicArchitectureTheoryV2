import Formal.SHIGURE.Part5.Transport.SolutionRuleTest
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 定理14.10　両端での非単射な評価輸送

## Implementation notes

二つの許容記録は同じ意味射の異なる証人を表す。始域、終域の
いずれを固定しても、評価値を一つにして解の区別を保てる。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.BitRules

/-- 許容記録を同じ恒等変更に送る。 -/
def arrow : AdmissibleGroupoid data (rules id).Q ⥤ ChangeGroupoid (Discrete Unit) :=
  (Functor.const _).obj (change _ (𝟙 (Discrete.mk ())))

/-- 規則の輸送と意味射の比較。 -/
def compare (f : Bool → Bool) :
    (reading f).admitted ⋙ arrow ≅ arrow ⋙ mapChanges (𝟭 _) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intros
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ (mapChanges (𝟭 _)).map (𝟙 _)
    rw [CategoryTheory.Functor.map_id])

/-- 原始ビットを保つ関手は全記録上の圏同値。 -/
theorem raw_equivalence : (reading id).raw.IsEquivalence := by
  apply Functor.isEquivalence_of_iso (F := 𝟭 _)
  exact NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)

/-- 読み取り前に固定する対象。 -/
def point : ModelGroupoid (Discrete Unit) := ⟨.mk ()⟩

variable (p : EndpointChoice)

/-- 記録に保持されたビットを比較不変に読み取る。 -/
def bit : Formula (RecordEndpointFiber arrow p point) Bool :=
  .leaf { obj := fun x => x.fst.obj
          map := fun f => f.fst.hom }

/-- 輸送先でビットを公開しない観測。 -/
def hidden : Formula (RecordEndpointFiber arrow p point) Unit :=
  .leaf ((Functor.const _).obj (Discrete.mk ()))

/-- 評価の葉の可換性。 -/
theorem leaf : Formula.Respects
    ((reading id).marked (𝟭 _) (compare id) p point) (bit p) (hidden p) (fun _ => ()) :=
  .leaf fun _ => rfl

/-- 許容条件と評価条件を保ち反映する例。どちらの端点でも同じ定理を適用できる。 -/
theorem equivalent :
    ((reading id).solutions (𝟭 _) (compare id) p point (leaf p)
      (V := Set.univ) (V' := Set.univ) (fun {_} _ => Set.mem_univ _)).IsEquivalence := by
  letI := raw_equivalence
  exact (reading id).solutions_equivalence _ _ _ _ _ _
    (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)

/-- 二点を潰す記録の輸送では充満性が失われる。 -/
theorem collapse_not_full : ¬ (reading (fun _ => false)).raw.Full := by
  intro h
  have e := (reading (fun _ => false)).raw.preimage
    (X := Discrete.mk false) (Y := Discrete.mk true) (𝟙 _)
  exact Bool.false_ne_true (Discrete.eq_of_hom e)

end SHIGURE.Transport.Solution.BitRules
