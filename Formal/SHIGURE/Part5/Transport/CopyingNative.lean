import Formal.SHIGURE.Part5.Transport.CopyingPoints
import Formal.SHIGURE.Part2.Recovery.SheafStructureIso

/-!
# 定理14.2　集合値モデルの複製と理論引き戻し

## Implementation notes

第4章の実現関手の値を第7章の局所分裂モデルとして比較する。
担体上では恒等を使えるが、翻訳項のグラフから選んだ値の一致には
機能性が必要になる。指定定義域の両向きの比較を先に行い、部分操作の
比較にはその同じ包含を用いる。
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite

namespace SHIGURE.Transport
open Copying SemanticChanges.CopyingTheory

variable {S T : Theory.{u}} (i : Interpretation S T) (R : Type u) [CommRing R] (M : Model T)

local notation "orig" => Functor.obj (constantCopyingModelFunctor T R) M
local notation "red" => Functor.obj (constantCopyingModelFunctor S R) (Interpretation.pullbackModel i M)
local notation "tr" => structurePullback i orig
local notation "base" => Spec (CommRingCat.of R)

/-- 翻訳した正の式により指定された部分集合と、その複製の部分層を比べる。 -/
theorem copy_locus {Γ : List S.signature.SortType} (p : Formula T.signature (Γ.map i.onSort))
    (P : Set (Assignment (i.pullback.obj M).obj.carrier Γ))
    (h : ∀ x, x ∈ P ↔ p.Holds M.obj (x.mapSorts i.onSort)) :
    ((constantPredicate base P).preimage
      (constantTupleMap base (i.pullback.obj M).obj.carrier Γ)).carrier =
      (predicate i orig p).carrier := by
  ext U a
  change _ ∈ (constantPredicate base P).carrier.obj U ↔
    (renameTuple i.onSort (orig).obj.carrier Γ).val.app U a ∈
      ((constantStructure base M.obj).interpretFormula p).carrier.obj U
  rw [mem_constantPredicate, mem_constantFormula_iff]
  apply forall_congr'
  intro z
  rw [point_reindex i R M U a z]
  exact h (nativeAssignmentAt (i.pullback.obj M).obj a z)

/-- ネイティブモデルの比較同型。部分操作も同じ切断上で比較する。 -/
def copy_component : (red).obj ≅ tr := by
  refine SheafStructure.isoOfCarrier (fun _ => Iso.refl _) ?_ ?_ ?_ ?_ ?_
  · intro f
    ext U a
    exact (total_graph i orig f U a).unique
      (copy_graph i R M U (.total f) a _ ((((red).obj.sections U).graph_total_iff f a _).mpr rfl))
      (total_graph i orig f U a).exists.choose_spec
  · intro q
    ext U a
    exact (quantity_graph i orig q U a).unique
      (copy_graph i R M U (.quantity q) a _
        ((((red).obj.sections U).graph_quantity_iff q a _).mpr rfl))
      (quantity_graph i orig q U a).exists.choose_spec
  · intro r
    exact copy_locus i R M (i.translation.relation r) _
      (i.pullback_relation_iff _ M.property r)
  · intro p
    exact copy_locus i R M (i.translation.partialDomain p) _
      (i.pullback_partialDomain_iff _ M.property p)
  · intro p
    ext U a
    have h : a.val ∈ (predicate i orig (i.translation.partialDomain p)).carrier.obj U :=
      (le_of_eq (copy_locus i R M (i.translation.partialDomain p) _
        (i.pullback_partialDomain_iff _ M.property p))) U a.property
    have t := (partial_graph i orig p U a.val).mp h
    exact t.unique (copy_graph i R M U (.partialOp p) a.val _
      ((((red).obj.sections U).graph_partial_iff p a.val _).mpr ⟨a.property, rfl⟩))
      t.exists.choose_spec

/-- 引き戻した元モデルを複製する関手と、複製して引き戻す関手の自然同型。 -/
def copyingNative :
    i.pullback ⋙ constantCopyingModelFunctor S R ≅
      constantCopyingModelFunctor T R ⋙ SemanticChanges.CopyingTheory.pullback i base :=
  NatIso.ofComponents (fun N => (zariskiCopyingProperty S base).isoMk (copy_component i R N))
    (by
      intro X Y f
      apply ObjectProperty.hom_ext
      apply SheafStructure.Hom.ext
      funext s
      change (constantCarrierMap base (f.hom.onSort (i.onSort s))) ≫ 𝟙 _ =
        𝟙 _ ≫ (constantCarrierMap base (f.hom.onSort (i.onSort s)))
      rw [Category.comp_id, Category.id_comp])

end SHIGURE.Transport
