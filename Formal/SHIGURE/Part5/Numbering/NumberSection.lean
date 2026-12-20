import Formal.SHIGURE.Part5.Numbering.NumberSingle

/-!
# 命題D.9・定理16.32　固定された根から大域切断を作る

## Implementation notes

番号付けの成分上で選んだ根の像を開閉部分スキームとして取り、その基底への射を
`isIso_of_singleton` で同型と判定する。一般の降下定理を経ずに、逆射と開埋込みの合成で
切断を構成し、幾何基点での値も同時に得る。像の幾何点は `nonempty_iff` で元の成分に
持ち上げるため、台空間の点の一致だけから射の一致を仮定する必要はない。
-/

open CategoryTheory AlgebraicGeometry
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U C R : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U) (p : C ⟶ U) (q : R ⟶ U)

/-- 命題D.9 の固定点対応に使う像の判定。基底上の有限射 `a` の像に台を持つ
幾何点は `push` の像に入る。有限性は番号付けの成分からの射に対し
`IsFinite.of_comp` で得る。 -/
private theorem exists_push_of_mem_range (a : C ⟶ R) [IsFinite a] (ha : a ≫ q = p)
    (y : Fiber x q) (hy : y.val (IsLocalRing.closedPoint Ω) ∈ Set.range a) :
    ∃ v : Fiber x p, push x p a ha v = y := by
  obtain ⟨z⟩ := (nonempty_iff y.val a).mpr hy
  exact ⟨⟨z.val, by rw [← ha, ← Category.assoc, z.property, y.property]⟩, Subtype.ext z.property⟩

/-- 命題D.9 の大域切断の存在に使う `evaluate` の補題。連結基底と幾何基点、
有限 étale 射 `q` は本文の仮定。`p` と `w` には番号付け被覆の開閉な成分と
その上の基点を、`a` と `ha` には一つの番号の根と基底との可換性を用いる。
`e` はその番号が成分を保つ置換すべてに固定されることから得る。 -/
theorem exists_section [ConnectedSpace U] [IsFinite p] [Etale p] [IsFinite q] [Etale q]
    (a : C ⟶ R) (ha : a ≫ q = p) (w : Fiber x p)
    (e : ∀ v : Fiber x p, push x p a ha v = push x p a ha w) :
    ∃ s : Section q, evaluate x q s = push x p a ha w := by
  haveI : IsFinite (a ≫ q) := ha.symm ▸ ‹IsFinite p›
  haveI : Etale (a ≫ q) := ha.symm ▸ ‹Etale p›
  haveI := IsFinite.of_comp a q
  haveI := Etale.of_comp a q
  let D : R.Opens := ⟨Set.range a, a.isOpenMap.isOpen_range⟩
  have hd : Set.range D.ι = Set.range a := D.range_ι
  haveI : IsClosedImmersion D.ι :=
    .of_isPreimmersion _ (by rw [hd]; exact a.isClosedMap.isClosed_range)
  have he (z : Fiber x (D.ι ≫ q)) : z.val ≫ D.ι = w.val ≫ a := by
    let y := push x (D.ι ≫ q) D.ι rfl z
    have hy : y.val (IsLocalRing.closedPoint Ω) ∈ Set.range a := by
      rw [← hd]
      exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := exists_push_of_mem_range x p q a ha y hy
    exact congrArg Subtype.val (hv.symm.trans (e v))
  haveI : Subsingleton (Fiber x (D.ι ≫ q)) :=
    ⟨fun y z => Subtype.ext ((cancel_mono D.ι).mp ((he y).trans (he z).symm))⟩
  haveI : Nonempty (Fiber x (D.ι ≫ q)) := by
    let b := IsOpenImmersion.lift D.ι a hd.ge
    have hb : b ≫ (D.ι ≫ q) = p := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    exact ⟨push x p b hb w⟩
  haveI := isIso_of_singleton x (D.ι ≫ q)
  refine ⟨⟨inv (D.ι ≫ q) ≫ D.ι, by rw [Category.assoc, IsIso.inv_hom_id]⟩, Subtype.ext ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    (he ⟨x ≫ inv (D.ι ≫ q), by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩)

end SHIGURE.Diagnostic.Numbering
