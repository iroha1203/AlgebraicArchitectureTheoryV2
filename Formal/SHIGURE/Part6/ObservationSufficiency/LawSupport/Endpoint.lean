import Formal.SHIGURE.Part6.ObservationSufficiency.GroupTest
import Formal.SHIGURE.Part5.Transport.EndpointClass

/-!
# 系20.16　同型比較の適合性を観測から判定する条件

## Implementation notes

未知入力は左右の自己同型の直積全体であり、観測核の直積は
定理20.4 の核包含を判定するときに現れる。定理15.12 の剰余類の集合を経由して
終点での単射性だけに帰着する。観測関手全体の忠実性は仮定しない。
-/

namespace SHIGURE.LawSupport.Endpoint

open CategoryTheory Transport.Endpoint
universe u v w z
noncomputable section

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  (O : C ⥤ D) {X Y : C} (c : X ≅ Y)

/-- 系20.16 の指定比較と可換な端点変更の部分群。 -/
def changes : Subgroup (Aut X × Aut Y) :=
  Transport.Normalization.Marked.preserving c.hom (MonoidHom.fst _ _) (MonoidHom.snd _ _)

/-- 系20.16 の適合判定。積の二つの端点での可換性を調べる。 -/
theorem mem_changes (g : Aut X × Aut Y) :
    g ∈ changes c ↔ g.1.hom ≫ c.hom = c.hom ≫ g.2.hom := Iff.rfl

/-- 系20.16 の証明。定理20.4 の核包含は定理15.12 の情報損失集合が一点であることと同値。 -/
theorem kernel_iff :
    (project O X Y).ker ≤ changes c ↔ Subsingleton (Pair O X Y ⧸ compatible O c) := by
  constructor
  · intro h
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [QuotientGroup.eq]
    obtain ⟨p, hp⟩ := (pairEquiv O X Y).surjective (x⁻¹ * y)
    rw [← hp, pairEquiv_mem]
    exact h p.property
  · intro h g hg
    let p : (project O X Y).ker := ⟨g, hg⟩
    have e := QuotientGroup.eq.mp (h.elim ↑(1 : Pair O X Y) ↑(pairEquiv O X Y p))
    rw [inv_one, one_mul, pairEquiv_mem] at e
    exact e

/-- 系20.16。観測対からの判定十分性は終点での観測核が自明であることと同値。 -/
theorem sufficient_iff_kernel :
    Query.Sufficient (project O X Y) (fun g => g.1.hom ≫ c.hom = c.hom ≫ g.2.hom) ↔
      invisible O Y = ⊥ :=
  (Query.sufficient_mem_iff (project O X Y) (changes c)).trans
    ((kernel_iff O c).trans (singleton_iff O c))

/-- 系20.16 の終点観測の単射性による必要十分条件。 -/
theorem sufficient_iff :
    Query.Sufficient (project O X Y) (fun g => g.1.hom ≫ c.hom = c.hom ≫ g.2.hom) ↔
      Function.Injective (O.mapAut Y) :=
  (sufficient_iff_kernel O c).trans (MonoidHom.ker_eq_bot_iff _)

/-- 系20.16 の判定式。観測された正方形を調べれば元の正方形の可換性を判定できる。 -/
theorem observed_iff (h : Function.Injective (O.mapAut Y)) (a : Aut X) (b : Aut Y) :
    a.hom ≫ c.hom = c.hom ≫ b.hom ↔
      O.map a.hom ≫ O.map c.hom = O.map c.hom ≫ O.map b.hom := by
  constructor
  · intro he
    rw [← O.map_comp, ← O.map_comp, he]
  · intro he
    have e : O.mapAut Y (Aut.autMulEquivOfIso c a) = O.mapAut Y b := by
      rw [mapAut_conj]
      apply Aut.ext
      change (O.mapIso c).inv ≫ O.map a.hom ≫ O.map c.hom = O.map b.hom
      rw [Iso.inv_comp_eq]
      exact he
    have k := congrArg Iso.hom (h e)
    change c.inv ≫ a.hom ≫ c.hom = b.hom at k
    rwa [c.inv_comp_eq] at k

/-- 系20.16 の反例。終点で見えない非自明な自己同型は単位対と同じ観測を与え、適合性を破る。 -/
theorem hidden (k : invisible O Y) (hk : k ≠ 1) :
    project O X Y (1, k.val) = project O X Y (1, 1) ∧
    ((1, 1) : Aut X × Aut Y) ∈ changes c ∧ (1, k.val) ∉ changes c := by
  refine ⟨Prod.ext rfl ((MonoidHom.mem_ker.mp k.property).trans (map_one _).symm),
    (changes c).one_mem, ?_⟩
  intro h
  apply hk
  apply Subtype.ext
  apply Aut.ext
  apply (cancel_epi c.hom).mp
  change c.hom ≫ k.val.hom = c.hom ≫ 𝟙 Y
  rw [← (mem_changes c _).mp h]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

include c in
/-- 系20.16 の帰結。終点の単射性を始点へ移す。 -/
theorem source_injective (h : Function.Injective (O.mapAut Y)) :
    Function.Injective (O.mapAut X) := by
  intro a b hab
  apply (Aut.autMulEquivOfIso c).injective
  apply h
  rw [mapAut_conj, mapAut_conj, hab]

/-- 系20.16 の判定が十分なら両端の核が消滅する。 -/
theorem kernels
    (h : Query.Sufficient (project O X Y) (fun g => g.1.hom ≫ c.hom = c.hom ≫ g.2.hom)) :
    invisible O X = ⊥ ∧ invisible O Y = ⊥ :=
  ⟨(MonoidHom.ker_eq_bot_iff _).mpr (source_injective O c ((sufficient_iff O c).mp h)),
    (sufficient_iff_kernel O c).mp h⟩

/-- 系20.16 の判定が十分なら観測対そのものが単射。 -/
theorem project_injective
    (h : Query.Sufficient (project O X Y) (fun g => g.1.hom ≫ c.hom = c.hom ≫ g.2.hom)) :
    Function.Injective (project O X Y) := by
  have hi := (sufficient_iff O c).mp h
  intro a b e
  exact Prod.ext (source_injective O c hi (congrArg Prod.fst e)) (hi (congrArg Prod.snd e))

/-- 系20.16 の実現可能な観測対から元の端点変更の対を一意に回復する。 -/
theorem recover
    (h : Query.Sufficient (project O X Y) (fun g => g.1.hom ≫ c.hom = c.hom ≫ g.2.hom))
    (y : Set.range (project O X Y)) : ∃! g, project O X Y g = y.val := by
  obtain ⟨g, hg⟩ := y.property
  exact ⟨g, hg, fun _ he => project_injective O c h (he.trans hg.symm)⟩

end
end SHIGURE.LawSupport.Endpoint
