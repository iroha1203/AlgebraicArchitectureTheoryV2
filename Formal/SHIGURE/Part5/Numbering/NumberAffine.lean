import Formal.SHIGURE.Part5.Numbering.NumberFiber
import Formal.SHIGURE.Part5.Geometry.RootScheme

/-!
# 命題D.9・定理16.32　アフィン試験射上の根と切断

## Implementation notes

切断が冪零厚みにも依存する例を扱うため、体に限定せず試験環における多項式の零点と比較する。
ファイバーの台の点集合への置き換えは行わない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
variable {A B : Type u} [CommRing A] [CommRing B] (P : A[X]) (b : A →+* B)
  (x : Spec (.of B) ⟶ Spec (.of A)) (hb : Spec.map (ofHom b) = x)

/-- 命題D.9 末尾と例D.10 の試験環の根。アフィン試験射の係数写像 b に沿う
根代数の点は、根変数の値で決まる。 -/
def ringPoints :
    {φ : AdjoinRoot P →+* B // φ.comp (AdjoinRoot.of P) = b} ≃ {v : B // P.eval₂ b v = 0} where
  toFun φ := ⟨φ.val (AdjoinRoot.root P), by
    conv => lhs; arg 1; rw [← φ.property]
    rw [ ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]⟩
  invFun v := ⟨AdjoinRoot.lift b v.val v.property, AdjoinRoot.lift_comp_of v.property⟩
  left_inv φ := by
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext
    · rw [AdjoinRoot.lift_comp_of, φ.property]
    · rw [AdjoinRoot.lift_root]
  right_inv v := Subtype.ext (AdjoinRoot.lift_root v.property)

/-- 命題D.9 のアフィン試験射上の点。係数写像との対応 hb は Spec の充満忠実性で得る。 -/
def affinePoints : Fiber x (projection P) ≃ {v : B // P.eval₂ b v = 0} := by
  refine Equiv.trans ?_ (ringPoints P b)
  refine ⟨fun y => ⟨(Spec.preimage y.val).hom, ?_⟩,
    fun φ => ⟨Spec.map (ofHom φ.val), ?_⟩, fun y => Subtype.ext (Spec.map_preimage _),
    fun φ => Subtype.ext ?_⟩
  · have he := congrArg Spec.preimage (y.property.trans hb.symm)
    simp only [projection, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map] at he
    exact congrArg CommRingCat.Hom.hom he
  · rw [projection, ← Spec.map_comp, ← ofHom_comp, φ.property, hb]
  · exact congrArg CommRingCat.Hom.hom (Spec.preimage_map (ofHom φ.val))

/-- 命題D.9 の試験環における根の値。 -/
theorem affinePoints_apply (y : Fiber x (projection P)) :
    (affinePoints P b x hb y).val = (Spec.preimage y.val).hom (AdjoinRoot.root P) := rfl

/-- 命題D.9 末尾と例D.10 の大域切断の判定。恒等射上で根を計算する。 -/
def affineSections : Section (projection P) ≃ {v : A // P.eval v = 0} :=
  (affinePoints P (RingHom.id _) (𝟙 _) (by rw [ofHom_id, Spec.map_id])).trans
    (Equiv.subtypeEquiv (Equiv.refl _) fun _ => by simp)

/-- 例D.10 で大域切断の値をアフィン試験射で読む公式。 -/
theorem affineSections_evaluate (s : Section (projection P)) :
    (affinePoints P b x hb (evaluate x _ s)).val = b (affineSections P s).val := by
  rw [affinePoints_apply]
  change (Spec.preimage (x ≫ s.val)).hom _ = _
  rw [Spec.preimage_comp, ← hb, Spec.preimage_map]
  rfl

end SHIGURE.Diagnostic.Numbering
