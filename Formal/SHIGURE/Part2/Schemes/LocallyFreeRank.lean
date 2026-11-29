import Formal.SHIGURE.Part2.Schemes.ConstantRank

/-! # The locally constant rank of a finite locally free sheaf

Affine coefficient-module ranks agree on overlaps by the actual restriction
ring maps. They therefore define a function on scheme points, compatible
with arbitrary pullback and with the prescribed constant-rank predicate.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Scheme.Modules TopologicalSpace
open SHIGURE.CoefficientDescent

noncomputable section
universe u
variable {X Y : Scheme.{u}}

/-- Finite locally free rank is preserved by the given scalar extension. -/
private theorem rank_extendScalars {R S : CommRingCat.{u}} (f : R ⟶ S)
    (N : ModuleCat.{u} R) (finite : FiniteLocallyFree R N) (q : PrimeSpectrum S) :
    Module.rankAtStalk ((ModuleCat.extendScalars f.hom).obj N) q =
      Module.rankAtStalk N (q.comap f.hom) := by
  letI : Algebra R S := f.hom.toAlgebra
  letI := finite.finitePresentation
  letI := finite.flat
  exact (congrFun (Module.rankAtStalk_eq_of_equiv
    (extendScalarsTensorIso (B := S) N).toLinearEquiv) q).trans
      (Module.rankAtStalk_baseChange (R := R) (M := N) q)

/-- A restriction of an affine presentation computes the same rank. -/
private theorem rank_restrict_presentation {M : X.Modules} {U V : X.Opens}
    {hU : IsAffineOpen U} {hV : IsAffineOpen V} (inside : V ≤ U)
    (N : ModuleCat.{u} Γ(X, U)) (finite : FiniteLocallyFree Γ(X, U) N)
    (e : (tilde.functor Γ(X, U)).obj N ≅ M.restrict hU.fromSpec)
    (Q : ModuleCat.{u} Γ(X, V))
    (d : (tilde.functor Γ(X, V)).obj Q ≅ M.restrict hV.fromSpec)
    (q : PrimeSpectrum Γ(X, V)) :
    Module.rankAtStalk N (q.comap (X.presheaf.map (homOfLE inside).op).hom) =
      Module.rankAtStalk Q q := by
  let a := X.presheaf.map (homOfLE inside).op
  let e' := restrictTildePresentationIso (hV := hV) inside e
  let c := (tilde.fullyFaithfulFunctor (R := Γ(X, V))).preimageIso (e' ≪≫ d.symm)
  exact (rank_extendScalars a N finite q).symm.trans
    (congrFun (Module.rankAtStalk_eq_of_equiv c.toLinearEquiv) q)

/-- One affine presentation and a coefficient prime above a scheme point. -/
private structure RankChart (M : X.Modules) (x : X) where
  openSet : X.affineOpens
  point : PrimeSpectrum Γ(X, openSet.1)
  overPoint : openSet.property.fromSpec point = x
  module : ModuleCat.{u} Γ(X, openSet.1)
  finite : FiniteLocallyFree Γ(X, openSet.1) module
  presentation : (tilde.functor Γ(X, openSet.1)).obj module ≅
    M.restrict openSet.property.fromSpec

/-- Every stalk admits an affine finite-free rank chart. -/
private theorem rankChart_nonempty (M : X.Modules) (h : IsFiniteLocallyFreeModule M) (x : X) :
    Nonempty (RankChart M x) := by
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
  have hx : x ∈ Set.range U.property.fromSpec := by rw [U.property.range_fromSpec]; exact hxU
  obtain ⟨p, hp⟩ := hx
  obtain ⟨N, hn, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp h U
  exact ⟨⟨U, p, hp, N, hn, e⟩⟩

/-- Any two affine coefficient presentations give the same rank at a scheme point. -/
private theorem rankChart_value_eq {M : X.Modules} (h : IsFiniteLocallyFreeModule M)
    {x : X} (a b : RankChart M x) :
    Module.rankAtStalk a.module a.point = Module.rankAtStalk b.module b.point := by
  have hxA : x ∈ a.openSet.1 :=
    a.openSet.property.range_fromSpec.le ⟨a.point, a.overPoint⟩
  have hxB : x ∈ b.openSet.1 :=
    b.openSet.property.range_fromSpec.le ⟨b.point, b.overPoint⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, inside⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ a.openSet.1 ⊓ b.openSet.1 from ⟨hxA, hxB⟩)
      (a.openSet.1 ⊓ b.openSet.1).isOpen
  have hx : x ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hxW
  obtain ⟨q, hq⟩ := hx
  obtain ⟨Q, _, ⟨eQ⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp h ⟨W, hW⟩
  have pa : q.comap (X.presheaf.map (homOfLE (inside.trans inf_le_left)).op).hom = a.point := by
    apply a.openSet.property.fromSpec.isOpenEmbedding.injective
    change (Spec.map (X.presheaf.map (homOfLE (inside.trans inf_le_left)).op) ≫
      a.openSet.property.fromSpec) q = _
    rw [a.openSet.property.map_fromSpec hW (homOfLE (inside.trans inf_le_left)).op]
    exact hq.trans a.overPoint.symm
  have pb : q.comap (X.presheaf.map (homOfLE (inside.trans inf_le_right)).op).hom = b.point := by
    apply b.openSet.property.fromSpec.isOpenEmbedding.injective
    change (Spec.map (X.presheaf.map (homOfLE (inside.trans inf_le_right)).op) ≫
      b.openSet.property.fromSpec) q = _
    rw [b.openSet.property.map_fromSpec hW (homOfLE (inside.trans inf_le_right)).op]
    exact hq.trans b.overPoint.symm
  have ha := rank_restrict_presentation (U := a.openSet.1) (V := W) (hU := a.openSet.property)
    (hV := hW) (inside.trans inf_le_left)
    a.module a.finite a.presentation Q eQ q
  have hb := rank_restrict_presentation (U := b.openSet.1) (V := W) (hU := b.openSet.property)
    (hV := hW) (inside.trans inf_le_right)
    b.module b.finite b.presentation Q eQ q
  exact (congrArg (fun p => Module.rankAtStalk a.module p) pa).symm.trans
    (ha.trans (hb.symm.trans (congrArg (fun p => Module.rankAtStalk b.module p) pb)))

/-- The actual stalk rank, independent of the affine coefficient presentation. -/
def locallyFreeRank (M : X.Modules) (h : IsFiniteLocallyFreeModule M) (x : X) : ℕ :=
  let a := Classical.choice (rankChart_nonempty M h x)
  Module.rankAtStalk a.module a.point

/-- On every affine presentation the global rank is its coefficient stalk rank. -/
theorem locallyFreeRank_affine (M : X.Modules) (h : IsFiniteLocallyFreeModule M)
    {U : X.Opens} (hU : IsAffineOpen U) (N : ModuleCat.{u} Γ(X, U))
    (finite : FiniteLocallyFree Γ(X, U) N)
    (e : (tilde.functor Γ(X, U)).obj N ≅ M.restrict hU.fromSpec)
    (p : PrimeSpectrum Γ(X, U)) :
    locallyFreeRank M h (hU.fromSpec p) = Module.rankAtStalk N p :=
  rankChart_value_eq h (Classical.choice (rankChart_nonempty M h (hU.fromSpec p)))
    ⟨⟨U, hU⟩, p, rfl, N, finite, e⟩

/-- A finite locally free sheaf has locally constant rank, including rank zero. -/
theorem locallyFreeRank_isLocallyConstant (M : X.Modules) (h : IsFiniteLocallyFreeModule M) :
    IsLocallyConstant (locallyFreeRank M h) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let a := Classical.choice (rankChart_nonempty M h x)
  letI := a.finite.finitePresentation
  letI := a.finite.flat
  obtain ⟨V, hV, hpV, ranks⟩ :=
    (Module.isLocallyConstant_rankAtStalk (R := Γ(X, a.openSet.1)) (M := a.module)).exists_open a.point
  refine ⟨a.openSet.property.fromSpec '' V,
    a.openSet.property.fromSpec.isOpenEmbedding.isOpenMap _ hV,
    ⟨a.point, hpV, a.overPoint⟩, ?_⟩
  rintro y ⟨q, hq, rfl⟩
  rw [locallyFreeRank_affine M h a.openSet.property a.module a.finite a.presentation q]
  have hx : locallyFreeRank M h x = Module.rankAtStalk a.module a.point :=
    (congrArg (locallyFreeRank M h) a.overPoint).symm.trans
      (locallyFreeRank_affine M h a.openSet.property a.module a.finite a.presentation a.point)
  exact (ranks q hq).trans hx.symm

/-- The pointwise global rank agrees exactly with the existing constant-rank predicate. -/
theorem isFiniteLocallyFreeOfRank_iff_locallyFreeRank (M : X.Modules)
    (h : IsFiniteLocallyFreeModule M) (n : ℕ) :
    IsFiniteLocallyFreeOfRank M n ↔ ∀ x, locallyFreeRank M h x = n := by
  constructor
  · intro hn x
    let a := Classical.choice (rankChart_nonempty M h x)
    rw [← a.overPoint, locallyFreeRank_affine M h a.openSet.property a.module a.finite a.presentation]
    exact (hn.2 a.openSet).rank a.module a.presentation a.point
  · intro ranks
    refine ⟨h, fun U => ?_⟩
    obtain ⟨N, hn, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp h U
    refine ⟨N, ⟨e⟩, fun p => ?_⟩
    exact (locallyFreeRank_affine M h U.property N hn e p).symm.trans (ranks _)

/-- Arbitrary pullback computes the original rank at the image point. -/
theorem locallyFreeRank_pullback {M : X.Modules} (h : IsFiniteLocallyFreeModule M)
    (f : Y ⟶ X) (y : Y) :
    locallyFreeRank ((Scheme.Modules.pullback f).obj M) h.pullback y =
      locallyFreeRank M h (f y) := by
  let a := Classical.choice (rankChart_nonempty M h (f y))
  have hy : y ∈ f ⁻¹ᵁ a.openSet.1 :=
    a.openSet.property.range_fromSpec.le ⟨a.point, a.overPoint⟩
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hy (f ⁻¹ᵁ a.openSet.1).isOpen
  have hyr : y ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hyV
  obtain ⟨q, hq⟩ := hyr
  let c := f.appLE a.openSet.1 V inside
  let Q := (ModuleCat.extendScalars c.hom).obj a.module
  let finite := finiteLocallyFree_extendScalars c a.module a.finite
  let e := pullbackTildePresentationIso (hV := hV) inside a.presentation
  have point : q.comap c.hom = a.point := by
    apply a.openSet.property.fromSpec.isOpenEmbedding.injective
    change (Spec.map c ≫ a.openSet.property.fromSpec) q = _
    rw [IsAffineOpen.SpecMap_appLE_fromSpec f a.openSet.property hV inside]
    change f (hV.fromSpec q) = _
    rw [hq, a.overPoint]
  have hL : locallyFreeRank ((Scheme.Modules.pullback f).obj M) h.pullback y =
      Module.rankAtStalk Q q :=
    (congrArg (locallyFreeRank ((Scheme.Modules.pullback f).obj M) h.pullback) hq).symm.trans
      (locallyFreeRank_affine _ h.pullback hV Q finite e q)
  have hR : locallyFreeRank M h (f y) = Module.rankAtStalk a.module a.point :=
    (congrArg (locallyFreeRank M h) a.overPoint).symm.trans
      (locallyFreeRank_affine M h a.openSet.property a.module a.finite a.presentation a.point)
  exact hL.trans ((rank_extendScalars c a.module a.finite q).trans
    ((congrArg (fun p => Module.rankAtStalk a.module p) point).trans hR.symm))

/-- Isomorphisms of the actual sheaves preserve the global rank. -/
theorem locallyFreeRank_ofIso {M N : X.Modules}
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N)
    (e : M ≅ N) (x : X) : locallyFreeRank M hM x = locallyFreeRank N hN x := by
  let a := Classical.choice (rankChart_nonempty M hM x)
  have hL : locallyFreeRank M hM x = Module.rankAtStalk a.module a.point :=
    (congrArg (locallyFreeRank M hM) a.overPoint).symm.trans
      (locallyFreeRank_affine M hM a.openSet.property a.module a.finite a.presentation a.point)
  have hR : locallyFreeRank N hN x = Module.rankAtStalk a.module a.point :=
    (congrArg (locallyFreeRank N hN) a.overPoint).symm.trans
      (locallyFreeRank_affine N hN a.openSet.property a.module a.finite
        (a.presentation ≪≫ (restrictFunctor a.openSet.property.fromSpec).mapIso e) a.point)
  exact hL.trans hR.symm

/-- Simultaneous ranks of a family of finite locally free sheaves. -/
def locallyFreeRankVector {I : Type u} (M : I → X.Modules)
    (h : ∀ i, IsFiniteLocallyFreeModule (M i)) (x : X) : I → ℕ :=
  fun i => locallyFreeRank (M i) (h i) x

/-- Finite families have a locally constant rank vector. -/
theorem locallyFreeRankVector_isLocallyConstant {I : Type u} [Finite I]
    (M : I → X.Modules) (h : ∀ i, IsFiniteLocallyFreeModule (M i)) :
    IsLocallyConstant (locallyFreeRankVector M h) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have he : ∀ i, ∀ᶠ y in nhds x, locallyFreeRank (M i) (h i) y = locallyFreeRank (M i) (h i) x :=
    fun i => (locallyFreeRank_isLocallyConstant (M i) (h i)).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr he] with y hy
  exact funext hy

/-- The open rank-vector stratum, with no finiteness condition on its range. -/
def locallyFreeRankStratum {I : Type u} [Finite I]
    (M : I → X.Modules) (h : ∀ i, IsFiniteLocallyFreeModule (M i)) (n : I → ℕ) : X.Opens :=
  ⟨{x | locallyFreeRankVector M h x = n},
    (locallyFreeRankVector_isLocallyConstant M h).isOpen_fiber n⟩

/-- Each simultaneous rank stratum is also closed. -/
theorem locallyFreeRankStratum_closed {I : Type u} [Finite I]
    (M : I → X.Modules) (h : ∀ i, IsFiniteLocallyFreeModule (M i)) (n : I → ℕ) :
    IsClosed (locallyFreeRankStratum M h n : Set X) :=
  (locallyFreeRankVector_isLocallyConstant M h).isClopen_fiber n |>.isClosed

/-- Distinct rank vectors have disjoint strata. -/
theorem locallyFreeRankStratum_disjoint {I : Type u} [Finite I]
    (M : I → X.Modules) (h : ∀ i, IsFiniteLocallyFreeModule (M i)) :
    Pairwise fun n m => Disjoint (locallyFreeRankStratum M h n) (locallyFreeRankStratum M h m) := by
  intro n m hnm
  apply disjoint_iff.mpr
  apply le_antisymm
  · intro x hx
    exact (hnm (hx.1.symm.trans hx.2)).elim
  · exact bot_le

/-- All rank strata cover, even when infinitely many rank vectors occur. -/
theorem locallyFreeRankStratum_cover {I : Type u} [Finite I]
    (M : I → X.Modules) (h : ∀ i, IsFiniteLocallyFreeModule (M i)) :
    (⨆ n, locallyFreeRankStratum M h n) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr ⟨locallyFreeRankVector M h x, rfl⟩

/-- Each carrier restricts to its specified constant rank on a simultaneous stratum. -/
theorem locallyFreeRankStratum_rank {I : Type u} [Finite I]
    (M : I → X.Modules) (h : ∀ i, IsFiniteLocallyFreeModule (M i)) (n : I → ℕ) (i : I) :
    IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (locallyFreeRankStratum M h n).ι).obj (M i)) (n i) := by
  apply (isFiniteLocallyFreeOfRank_iff_locallyFreeRank _ (h i).pullback (n i)).mpr
  intro x
  rw [locallyFreeRank_pullback]
  exact congrFun x.property i

end
end SHIGURE.SchemeDescent
