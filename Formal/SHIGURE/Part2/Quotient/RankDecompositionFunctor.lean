import Formal.SHIGURE.Part2.Quotient.RankDecompositionGeometry
import Formal.SHIGURE.Part2.Schemes.LocallyFreeRank

/-! # Extracting the actual rank partition

Every finite locally free realization restricts to its simultaneous clopen
rank strata. Structure isomorphisms restrict on the same strata, and actual
pullback takes the strata to their inverse images.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig)
variable [Finite sig.SortType]

/-- A clopen partition indexed by all rank vectors. -/
private structure RankPartition (T : Scheme.{u}) where
  opens : (sig.SortType → ℕ) → T.Opens
  closed (n : sig.SortType → ℕ) : IsClosed (opens n : Set T)
  disjoint : Pairwise fun n m => Disjoint (opens n) (opens m)
  cover : (⨆ n, opens n) = ⊤

omit [Finite sig.SortType] in
/-- A rank partition is determined by its open subsets. -/
private theorem RankPartition.ext {T : Scheme.{u}} (U V : RankPartition (sig := sig) T)
    (h : U.opens = V.opens) : U = V := by
  cases U
  cases V
  cases h
  rfl

/-- Restrict a realization to the pieces of a given rank partition. -/
private def partitionRealization {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k))
    (A : SchemeTensorStructure T sig) (qc : ∀ s, IsQuasiCoherentModule (A.carrier s))
    (laws : SatisfiesSchemeLaws P b A) (U : RankPartition (sig := sig) T)
    (ranks : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U.opens n).ι).obj (A.carrier s)) (n s)) :
    RankDecompositionData P T where
  base := b
  opens := U.opens
  closed := U.closed
  disjoint := U.disjoint
  cover := U.cover
  piece n := ⟨(schemeStructurePullback (U.opens n).ι ⟨A, qc⟩).obj,
    ⟨ranks n, SatisfiesSchemeLaws.pullback laws (U.opens n).ι⟩⟩

/-- Restrict a structure isomorphism along equal rank partitions. -/
private def partitionRealizationHom {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)}
    {A B : SchemeTensorStructure T sig}
    {qcA : ∀ s, IsQuasiCoherentModule (A.carrier s)}
    {qcB : ∀ s, IsQuasiCoherentModule (B.carrier s)}
    {lawsA : SatisfiesSchemeLaws P b A} {lawsB : SatisfiesSchemeLaws P c B}
    {U V : RankPartition (sig := sig) T}
    {rA : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U.opens n).ι).obj (A.carrier s)) (n s)}
    {rB : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (V.opens n).ι).obj (B.carrier s)) (n s)}
    (hb : b = c) (hU : U = V) (e : A ≅ B) :
    partitionRealization P b A qcA lawsA U rA ⟶ partitionRealization P c B qcB lawsB V rB := by
  subst c
  subst V
  refine ⟨rfl, rfl, fun n => ?_⟩
  exact ObjectProperty.isoMk _ ((ObjectProperty.ι _).mapIso
    ((schemeStructurePullbackFunctor (U.opens n).ι).mapIso (ObjectProperty.isoMk _ e)))

omit [Finite sig.SortType] in
/-- Reading a partition-restricted map on one sort gives its actual module
pullback; heterogeneous equality records the equality transport of strata. -/
private theorem partitionRealizationHom_onSort_heq {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)}
    {A B : SchemeTensorStructure T sig}
    {qcA : ∀ s, IsQuasiCoherentModule (A.carrier s)}
    {qcB : ∀ s, IsQuasiCoherentModule (B.carrier s)}
    {lawsA : SatisfiesSchemeLaws P b A} {lawsB : SatisfiesSchemeLaws P c B}
    {U V : RankPartition (sig := sig) T}
    {rA : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U.opens n).ι).obj (A.carrier s)) (n s)}
    {rB : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (V.opens n).ι).obj (B.carrier s)) (n s)}
    (hb : b = c) (hU : U = V) (e : A ≅ B)
    (n : sig.SortType → ℕ) (s : sig.SortType) :
    HEq (((partitionRealizationHom P (qcA := qcA) (qcB := qcB)
      (lawsA := lawsA) (lawsB := lawsB) (rA := rA) (rB := rB) hb hU e).piece n).hom.hom.onSort s)
      ((Scheme.Modules.pullback (U.opens n).ι).map (e.hom.onSort s)) := by
  subst c
  subst V
  rfl

omit [Finite sig.SortType] in
/-- Restriction to rank pieces preserves identity structure isomorphisms. -/
private theorem partitionRealizationHom_id {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A : SchemeTensorStructure T sig}
    {qc : ∀ s, IsQuasiCoherentModule (A.carrier s)}
    {laws : SatisfiesSchemeLaws P b A} {U : RankPartition (sig := sig) T}
    {r : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U.opens n).ι).obj (A.carrier s)) (n s)} :
    partitionRealizationHom P (qcA := qc) (qcB := qc) (lawsA := laws) (lawsB := laws)
      (rA := r) (rB := r) rfl rfl (Iso.refl A) =
        𝟙 (partitionRealization P b A qc laws U r) := by
  apply RankDecompositionData.Hom.ext
  intro n
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  exact (Scheme.Modules.pullback (U.opens n).ι).map_id (A.carrier s)

omit [Finite sig.SortType] in
/-- Restriction to rank pieces preserves composition of structure isomorphisms. -/
private theorem partitionRealizationHom_comp {T : Scheme.{u}}
    {b c d : T ⟶ Spec (CommRingCat.of k)} {A B C : SchemeTensorStructure T sig}
    {qcA : ∀ s, IsQuasiCoherentModule (A.carrier s)}
    {qcB : ∀ s, IsQuasiCoherentModule (B.carrier s)}
    {qcC : ∀ s, IsQuasiCoherentModule (C.carrier s)}
    {lawsA : SatisfiesSchemeLaws P b A} {lawsB : SatisfiesSchemeLaws P c B}
    {lawsC : SatisfiesSchemeLaws P d C} {U V W : RankPartition (sig := sig) T}
    {rA : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U.opens n).ι).obj (A.carrier s)) (n s)}
    {rB : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (V.opens n).ι).obj (B.carrier s)) (n s)}
    {rC : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (W.opens n).ι).obj (C.carrier s)) (n s)}
    (hb : b = c) (hc : c = d) (hU : U = V) (hV : V = W) (e : A ≅ B) (f : B ≅ C) :
    partitionRealizationHom P (qcA := qcA) (qcB := qcC) (lawsA := lawsA) (lawsB := lawsC)
      (rA := rA) (rB := rC) (hb.trans hc) (hU.trans hV) (e ≪≫ f) =
    partitionRealizationHom P (qcA := qcA) (qcB := qcB) (lawsA := lawsA) (lawsB := lawsB)
      (rA := rA) (rB := rB) hb hU e ≫
    partitionRealizationHom P (qcA := qcB) (qcB := qcC) (lawsA := lawsB) (lawsB := lawsC)
      (rA := rB) (rB := rC) hc hV f := by
  subst c
  subst d
  subst V
  subst W
  apply RankDecompositionData.Hom.ext
  intro n
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  exact (Scheme.Modules.pullback (U.opens n).ι).map_comp (e.hom.onSort s) (f.hom.onSort s)

/-- The simultaneous stalk ranks give the canonical clopen partition. -/
private def unrankedPartition {T : Scheme.{u}} (E : UnrankedRealization P T) :
    RankPartition (sig := sig) T where
  opens := locallyFreeRankStratum E.obj.2.carrier E.property.1
  closed := locallyFreeRankStratum_closed E.obj.2.carrier E.property.1
  disjoint := locallyFreeRankStratum_disjoint E.obj.2.carrier E.property.1
  cover := locallyFreeRankStratum_cover E.obj.2.carrier E.property.1

/-- Restrict the actual realization to every simultaneous rank stratum. -/
def unrankedRankDecomposition {T : Scheme.{u}} (E : UnrankedRealization P T) :
    RankDecompositionData P T :=
  partitionRealization P E.obj.1.as E.obj.2 (fun s => (E.property.1 s).quasiCoherent)
    E.property.2 (unrankedPartition P E)
    (locallyFreeRankStratum_rank E.obj.2.carrier E.property.1)

/-- Read the underlying structure isomorphism of a realization-groupoid arrow. -/
private def unrankedStructureIso {T : Scheme.{u}}
    {E F : Core (UnrankedRealization P T)} (e : E ⟶ F) : E.of.obj.2 ≅ F.of.obj.2 where
  hom := e.iso.hom.hom.2
  inv := e.iso.inv.hom.2
  hom_inv_id := congrArg (fun m : E.of ⟶ E.of => m.hom.2) e.iso.hom_inv_id
  inv_hom_id := congrArg (fun m : F.of ⟶ F.of => m.hom.2) e.iso.inv_hom_id

/-- A structure isomorphism preserves the canonical rank partition. -/
private theorem unrankedPartition_eq {T : Scheme.{u}}
    {E F : Core (UnrankedRealization P T)} (e : E ⟶ F) :
    unrankedPartition P E.of = unrankedPartition P F.of := by
  apply RankPartition.ext
  funext n
  apply TopologicalSpace.Opens.ext
  funext x
  have hr : locallyFreeRankVector E.of.obj.2.carrier E.of.property.1 x =
      locallyFreeRankVector F.of.obj.2.carrier F.of.property.1 x := by
    funext s
    exact locallyFreeRank_ofIso (E.of.property.1 s) (F.of.property.1 s)
      (schemeTensorCarrierIso (unrankedStructureIso P e) s) x
  exact congrArg (fun r => r = n) hr

/-- Actual structure isomorphisms restrict functorially on all rank strata. -/
def unrankedToRankDecomposition (T : Scheme.{u}) :
    Core (UnrankedRealization P T) ⥤ RankDecompositionData P T where
  obj E := unrankedRankDecomposition P E.of
  map e := partitionRealizationHom P (Discrete.eq_of_hom e.iso.hom.hom.1)
    (unrankedPartition_eq P e) (unrankedStructureIso P e)
  map_id E := partitionRealizationHom_id P
  map_comp {E F H} e f := by
    have hi : unrankedStructureIso P (e ≫ f) =
        unrankedStructureIso P e ≪≫ unrankedStructureIso P f := by
      apply Iso.ext
      rfl
    rw [hi]
    exact partitionRealizationHom_comp P
      (Discrete.eq_of_hom e.iso.hom.hom.1) (Discrete.eq_of_hom f.iso.hom.hom.1)
      (unrankedPartition_eq P e) (unrankedPartition_eq P f)
      (unrankedStructureIso P e) (unrankedStructureIso P f)

/-- Project the actual canonical functor map before reading its dependent
rank-piece fields. This keeps the rank partition's closed value opaque. -/
private theorem unrankedToRankDecomposition_map_eq {T : Scheme.{u}}
    {E F : Core (UnrankedRealization P T)} (e : E ⟶ F) :
    (unrankedToRankDecomposition P T).map e =
      partitionRealizationHom P
        (b := E.of.obj.1.as) (c := F.of.obj.1.as)
        (A := E.of.obj.2) (B := F.of.obj.2)
        (qcA := fun s => (E.of.property.1 s).quasiCoherent)
        (qcB := fun s => (F.of.property.1 s).quasiCoherent)
        (lawsA := E.of.property.2) (lawsB := F.of.property.2)
        (U := unrankedPartition P E.of) (V := unrankedPartition P F.of)
        (rA := locallyFreeRankStratum_rank E.of.obj.2.carrier E.of.property.1)
        (rB := locallyFreeRankStratum_rank F.of.obj.2.carrier F.of.property.1)
        (Discrete.eq_of_hom e.iso.hom.hom.1) (unrankedPartition_eq P e)
        (unrankedStructureIso P e) := rfl

/-- Canonical rank restriction acts on each carrier by its actual module
pullback. The heterogeneous form retains the explicit open-stratum transport. -/
theorem unrankedToRankDecomposition_map_onSort_heq {T : Scheme.{u}}
    {E F : Core (UnrankedRealization P T)} (e : E ⟶ F)
    (n : sig.SortType → ℕ) (s : sig.SortType) :
    HEq ((((unrankedToRankDecomposition P T).map e).piece n).hom.hom.onSort s)
      ((Scheme.Modules.pullback ((unrankedRankDecomposition P E.of).opens n).ι).map
        (e.iso.hom.hom.2.onSort s)) := by
  have h := partitionRealizationHom_onSort_heq P
    (b := E.of.obj.1.as) (c := F.of.obj.1.as)
    (A := E.of.obj.2) (B := F.of.obj.2)
    (qcA := fun s => (E.of.property.1 s).quasiCoherent)
    (qcB := fun s => (F.of.property.1 s).quasiCoherent)
    (lawsA := E.of.property.2) (lawsB := F.of.property.2)
    (U := unrankedPartition P E.of) (V := unrankedPartition P F.of)
    (rA := locallyFreeRankStratum_rank E.of.obj.2.carrier E.of.property.1)
    (rB := locallyFreeRankStratum_rank F.of.obj.2.carrier F.of.property.1)
    (Discrete.eq_of_hom e.iso.hom.hom.1) (unrankedPartition_eq P e)
    (unrankedStructureIso P e) n s
  have hm := congr_arg_heq
    (fun m : (unrankedToRankDecomposition P T).obj E ⟶
      (unrankedToRankDecomposition P T).obj F => (m.piece n).hom.hom.onSort s)
    (unrankedToRankDecomposition_map_eq P e)
  exact hm.trans h

/-- Pullback takes every actual rank stratum to its inverse image. -/
theorem unrankedRankDecomposition_pullback_opens {T U : Scheme.{u}}
    (E : UnrankedRealization P T) (f : U ⟶ T) (n : sig.SortType → ℕ) :
    (unrankedRankDecomposition P ((unrankedPullback P f).obj E)).opens n =
      f ⁻¹ᵁ (unrankedRankDecomposition P E).opens n := by
  apply TopologicalSpace.Opens.ext
  funext x
  have hr : locallyFreeRankVector
      ((unrankedPullback P f).obj E).obj.2.carrier ((unrankedPullback P f).obj E).property.1 x =
      locallyFreeRankVector E.obj.2.carrier E.property.1 (f x) := by
    funext s
    exact locallyFreeRank_pullback (E.property.1 s) f x
  exact congrArg (fun r => r = n) hr

end
end SHIGURE.RealizationFamilies.Quotient
