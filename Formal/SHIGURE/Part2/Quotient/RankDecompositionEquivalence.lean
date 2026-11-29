import Formal.SHIGURE.Part2.Quotient.RankDecompositionGluing
import Formal.SHIGURE.Part2.Quotient.RankDecompositionFunctor
import Formal.SHIGURE.Part2.Schemes.PseudofunctorFiberTransport

/-! # Gluing the actual clopen rank decomposition

The inverse of Chapter 6.4 glues the actual realization on every member of an
arbitrary, possibly infinite, disjoint clopen partition. Empty overlaps carry
the unique structure maps. Effective quasi-coherent descent glues the carriers
and every primitive operation, and reflects finite local freeness and Laws.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) [Finite sig.SortType]

/-- The empty covering family witnesses the sheaf condition on an empty test scheme. -/
private def emptyFppfCover (X : Scheme.{u}) [IsEmpty X] : FppfCover.{u,u} X where
  I₀ := PEmpty
  X := fun i => nomatch i
  f := fun i => nomatch i
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x => isEmptyElim x, fun i => nomatch i⟩

/-- Module morphisms on an empty scheme agree by the actual empty-cover comparison. -/
private theorem emptyModuleHom_ext {X : Scheme.{u}} [IsEmpty X]
    {M N : X.Modules} (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (f g : M ⟶ N) : f = g :=
  quasiCoherentMap_eq_of_fppf (emptyFppfCover X) hM hN (fun i => nomatch i)

omit [Finite sig.SortType] in
/-- Actual realization maps on an empty overlap are unique, carrier by carrier. -/
private theorem emptyUnrankedHom_ext {X : Scheme.{u}} [IsEmpty X]
    {A B : UnrankedRealization P X} (f g : A ⟶ B) : f = g := by
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    exact emptyModuleHom_ext (A.property.1 s).quasiCoherent
      (B.property.1 s).quasiCoherent _ _

/-- Zero carrier maps define the unique primitive structure map on an empty overlap. -/
private def emptyUnrankedHom {X : Scheme.{u}} [IsEmpty X]
    (A B : UnrankedRealization P X) : A ⟶ B :=
  ObjectProperty.homMk
    (Discrete.eqToHom ((AlgebraicGeometry.isInitialOfIsEmpty (X := X)).hom_ext A.obj.1.as B.obj.1.as),
      { onSort := fun _ => 0
        preservesTotal := fun _ => emptyModuleHom_ext
          (tensorModules_isQuasiCoherent A.obj.2.carrier
            (fun s => (A.property.1 s).quasiCoherent) _)
          (B.property.1 _).quasiCoherent _ _
        preservesQuantity := fun _ => emptyModuleHom_ext
          (tensorModules_isQuasiCoherent A.obj.2.carrier
            (fun s => (A.property.1 s).quasiCoherent) _)
          (B.property.1 _).quasiCoherent _ _ })

/-- The actual rank strata form an open covering family, with no finiteness
requirement on the set of nonempty strata. -/
def rankPartitionCover {T : Scheme.{u}} (D : RankDecompositionData P T) :
    Scheme.OpenCover.{u} T where
  I₀ := sig.SortType → ℕ
  X n := D.opens n
  f n := (D.opens n).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun _ => inferInstance⟩
    intro x
    have hx : x ∈ ⨆ n, D.opens n := by rw [D.cover]; trivial
    obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨n, ⟨⟨x, hn⟩, rfl⟩⟩

/-- The disjoint open partition is also an actual fppf covering family. -/
def rankPartitionFppfCover {T : Scheme.{u}} (D : RankDecompositionData P T) :
    FppfCover.{u,u} T :=
  (rankPartitionCover P D).changeProp (fun n =>
    ⟨inferInstanceAs (Flat (D.opens n).ι),
      inferInstanceAs (LocallyOfFinitePresentation (D.opens n).ι)⟩)

omit [Finite sig.SortType] in
/-- A test scheme mapping to two distinct disjoint strata is empty. -/
private theorem rankOverlap_isEmpty {T Y : Scheme.{u}} (D : RankDecompositionData P T)
    {n m : sig.SortType → ℕ} (hne : n ≠ m)
    (p : Y ⟶ D.opens n) (r : Y ⟶ D.opens m)
    (eq : p ≫ (D.opens n).ι = r ≫ (D.opens m).ι) : IsEmpty Y := by
  refine ⟨fun y => ?_⟩
  have hy : (p ≫ (D.opens n).ι) y = (r ≫ (D.opens m).ι) y :=
    congrArg (fun f : Y ⟶ T => f y) eq
  have both : ((D.opens n).ι (p y)) ∈ D.opens n ⊓ D.opens m :=
    ⟨(p y).property, hy.symm ▸ (r y).property⟩
  have disj := (D.disjoint hne).eq_bot
  rw [disj] at both
  exact both

/-- Forget the constant-rank predicate on one piece while retaining its
actual base map, carrier sheaves, operations, and written Laws. -/
def rankPieceUnranked {T : Scheme.{u}} (D : RankDecompositionData P T)
    (n : sig.SortType → ℕ) : UnrankedRealization P (D.opens n) :=
  ⟨(Discrete.mk ((D.opens n).ι ≫ D.base), (D.piece n).obj),
    ⟨fun s => ((D.piece n).property.1 s).1, (D.piece n).property.2⟩⟩

/-- The overlap map is identity on one stratum and unique on an empty overlap. -/
private def rankPieceTransition {T Y : Scheme.{u}} (D : RankDecompositionData P T)
    (q : Y ⟶ T) {n m : sig.SortType → ℕ}
    (p : Y ⟶ D.opens n) (r : Y ⟶ D.opens m)
    (hp : p ≫ (D.opens n).ι = q) (hr : r ≫ (D.opens m).ι = q) :
    (unrankedPullback P p).obj (rankPieceUnranked P D n) ⟶
      (unrankedPullback P r).obj (rankPieceUnranked P D m) := by
  by_cases h : n = m
  · subst m
    have same : p = r := (cancel_mono (D.opens n).ι).1 (hp.trans hr.symm)
    subst r
    exact 𝟙 _
  · letI := rankOverlap_isEmpty P D h p r (hp.trans hr.symm)
    exact emptyUnrankedHom P _ _

omit [Finite sig.SortType] in
/-- The chosen overlap map restricts to the identity on each original piece. -/
private theorem rankPieceTransition_self {T Y : Scheme.{u}}
    (D : RankDecompositionData P T) (q : Y ⟶ T) {n : sig.SortType → ℕ}
    (p : Y ⟶ D.opens n) (hp : p ≫ (D.opens n).ι = q) :
    rankPieceTransition P D q p p hp hp = 𝟙 _ := by
  simp only [rankPieceTransition, dite_true]

/-- Pulling the identity map through an abstract pseudofunctor cancels
its composition comparison. This keeps concrete carrier pullback opaque. -/
private theorem pullHom_identity
    (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1})
    {X Y Z : Scheme.{u}} (p : Y ⟶ X) (g : Z ⟶ Y)
    (A : F.obj (.mk (op X))) :
    pullHom (F := F) (𝟙 ((F.map p.op.toLoc).toFunctor.obj A))
      g (g ≫ p) (g ≫ p) rfl rfl = 𝟙 _ := by
  dsimp only [pullHom]
  rw [(F.map g.op.toLoc).toFunctor.map_id ((F.map p.op.toLoc).toFunctor.obj A)]
  erw [Category.id_comp]
  exact Cat.Hom.hom_inv_id_toNatTrans_app
    (F.mapComp' p.op.toLoc g.op.toLoc (g ≫ p).op.toLoc rfl) A

/-- Empty pairwise intersections and the identity on each stratum give
an actual structured descent datum on the original rank cover. -/
def rankPieceDescentData {T : Scheme.{u}} (D : RankDecompositionData P T) :
    RankGluing.FppfRealizationDescentData P (rankPartitionFppfCover P D) where
  obj := rankPieceUnranked P D
  hom _ q _ _ p r hp hr := rankPieceTransition P D q p r hp hr
  pullHom_hom Y' Y g q q' hq n m p r hp hr gp gr hgp hgr := by
    by_cases h : n = m
    · subst m
      have same : p = r := (cancel_mono (D.opens n).ι).1 (hp.trans hr.symm)
      subst r
      subst gp
      subst gr
      rw [rankPieceTransition_self, rankPieceTransition_self]
      exact pullHom_identity (unrankedStructuresPseudofunctor P) p g (rankPieceUnranked P D n)
    · letI := rankOverlap_isEmpty P D h p r (hp.trans hr.symm)
      letI : IsEmpty Y' := ⟨fun y => isEmptyElim (g y)⟩
      exact emptyUnrankedHom_ext P _ _
  hom_self _ q _ p hp := rankPieceTransition_self P D q p hp
  hom_comp Y q n m l p r t hp hr ht := by
    by_cases h : n = m
    · subst m
      have same : p = r := (cancel_mono (D.opens n).ι).1 (hp.trans hr.symm)
      subst r
      rw [rankPieceTransition_self]
      exact Category.id_comp _
    · letI := rankOverlap_isEmpty P D h p r (hp.trans hr.symm)
      exact emptyUnrankedHom_ext P _ _

/-- Glue all actual rank pieces by effective module-and-operation descent.
The number of strata and their ranks may be unbounded. -/
def glueRankPieces {T : Scheme.{u}} (D : RankDecompositionData P T) :
    UnrankedRealization P T :=
  RankGluing.realizationDescendedObject P (rankPartitionFppfCover P D)
    (rankPieceDescentData P D)

/-- Pulling the glued realization back to any original clopen rank stratum
recovers its prescribed primitive structure and its actual coefficient map. -/
def glueRankPiecesLocalIso {T : Scheme.{u}} (D : RankDecompositionData P T)
    (n : sig.SortType → ℕ) :
    (unrankedPullback P (D.opens n).ι).obj (glueRankPieces P D) ≅
      rankPieceUnranked P D n :=
  RankGluing.realizationDescendedObjectLocalIso P (rankPartitionFppfCover P D)
    (rankPieceDescentData P D) n

omit [Finite sig.SortType] in
/-- The coefficient map obtained by descent is the original coefficient map
of the partition, since every original open inclusion recovers it. -/
theorem glueRankPieces_base {T : Scheme.{u}} (D : RankDecompositionData P T) :
    (glueRankPieces P D).obj.1.as = D.base := by
  apply fppfCover_hom_ext (rankPartitionFppfCover P D)
  intro n
  exact Discrete.eq_of_hom (glueRankPiecesLocalIso P D n).hom.hom.1

/-- Forget the coefficient component of an actual realization isomorphism. -/
private def unrankedIsoOnStructure {T : Scheme.{u}} {A B : UnrankedRealization P T}
    (e : A ≅ B) : A.obj.2 ≅ B.obj.2 where
  hom := e.hom.hom.2
  inv := e.inv.hom.2
  hom_inv_id := congrArg (fun f : A ⟶ A => f.hom.2) e.hom_inv_id
  inv_hom_id := congrArg (fun f : B ⟶ B => f.hom.2) e.inv_hom_id

/-- Build a realization isomorphism from an actual base equality and
primitive-structure isomorphism, before any dependent open transport. -/
private def unrankedIsoOfStructure {T : Scheme.{u}} {E F : UnrankedRealization P T}
    (hb : E.obj.1.as = F.obj.1.as) (e : E.obj.2 ≅ F.obj.2) : E ≅ F :=
  ObjectProperty.isoMk _ (Iso.prod (eqToIso (congrArg Discrete.mk hb)) e)

omit [Finite sig.SortType] in
/-- A glued carrier has exactly the prescribed rank at every point of
an original stratum; the proof uses actual local carrier isomorphisms. -/
theorem glueRankPieces_rank_on {T : Scheme.{u}} (D : RankDecompositionData P T)
    (n : sig.SortType → ℕ) (x : T) (hx : x ∈ D.opens n) :
    locallyFreeRankVector (glueRankPieces P D).obj.2.carrier
      (glueRankPieces P D).property.1 x = n := by
  funext s
  let y : D.opens n := ⟨x, hx⟩
  let e := schemeTensorCarrierIso (unrankedIsoOnStructure P (glueRankPiecesLocalIso P D n)) s
  have rankPiece := (isFiniteLocallyFreeOfRank_iff_locallyFreeRank _
    ((D.piece n).property.1 s).1 (n s)).mp ((D.piece n).property.1 s) y
  exact (locallyFreeRank_pullback ((glueRankPieces P D).property.1 s)
    (D.opens n).ι y).symm.trans
      ((locallyFreeRank_ofIso ((glueRankPieces P D).property.1 s).pullback
        ((D.piece n).property.1 s).1 e y).trans rankPiece)

/-- The canonical simultaneous rank partition of the glued realization is
the original arbitrary clopen partition, including every empty stratum. -/
theorem glueRankPieces_opens {T : Scheme.{u}} (D : RankDecompositionData P T) :
    (unrankedRankDecomposition P (glueRankPieces P D)).opens = D.opens := by
  funext n
  apply TopologicalSpace.Opens.ext
  funext x
  apply propext
  constructor
  · intro hx
    have covering : x ∈ ⨆ m, D.opens m := by rw [D.cover]; trivial
    obtain ⟨m, hm⟩ := TopologicalSpace.Opens.mem_iSup.mp covering
    have hmn : m = n := (glueRankPieces_rank_on P D m x hm).symm.trans hx
    exact hmn ▸ hm
  · exact glueRankPieces_rank_on P D n x

/-- Restrict an actual realization to a specified disjoint clopen rank partition. -/
private def restrictionData {T : Scheme.{u}} (E : UnrankedRealization P T)
    (U : (sig.SortType → ℕ) → T.Opens)
    (closed : ∀ n, IsClosed (U n : Set T))
    (disjoint : Pairwise fun n m => Disjoint (U n) (U m))
    (cover : (⨆ n, U n) = ⊤)
    (ranks : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U n).ι).obj (E.obj.2.carrier s)) (n s)) :
    RankDecompositionData P T where
  base := E.obj.1.as
  opens := U
  closed := closed
  disjoint := disjoint
  cover := cover
  piece n := ⟨(schemeStructurePullback (U n).ι ((unrankedToQuasiCoherent P T).obj E)).obj,
    ⟨ranks n, SatisfiesSchemeLaws.pullback E.property.2 (U n).ι⟩⟩

/-- Local recovery maps produce a rank-data map after identifying base and partition. -/
private def restrictionDataRecoveryHom {T : Scheme.{u}}
    (E : UnrankedRealization P T) (D : RankDecompositionData P T)
    (U : (sig.SortType → ℕ) → T.Opens)
    (closed : ∀ n, IsClosed (U n : Set T))
    (disjoint : Pairwise fun n m => Disjoint (U n) (U m))
    (cover : (⨆ n, U n) = ⊤)
    (ranks : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U n).ι).obj (E.obj.2.carrier s)) (n s))
    (hb : E.obj.1.as = D.base) (hU : U = D.opens)
    (recover : ∀ n, (unrankedPullback P (D.opens n).ι).obj E ≅ rankPieceUnranked P D n) :
    restrictionData P E U closed disjoint cover ranks ⟶ D := by
  rcases D with ⟨b, V, hc, hd, hv, pieces⟩
  dsimp at hb hU
  subst b
  subst V
  refine ⟨rfl, rfl, fun n => ?_⟩
  exact ObjectProperty.isoMk _ (unrankedIsoOnStructure P (recover n))

/-- Gluing followed by canonical rank restriction recovers the original
piece objects and their primitive operations, as an isomorphism of rank data. -/
def glueRankPiecesCounit {T : Scheme.{u}} (D : RankDecompositionData P T) :
    unrankedRankDecomposition P (glueRankPieces P D) ≅ D := by
  exact asIso (restrictionDataRecoveryHom P (glueRankPieces P D) D
    (locallyFreeRankStratum (glueRankPieces P D).obj.2.carrier (glueRankPieces P D).property.1)
    (locallyFreeRankStratum_closed _ _) (locallyFreeRankStratum_disjoint _ _)
    (locallyFreeRankStratum_cover _ _) (locallyFreeRankStratum_rank _ _)
    (glueRankPieces_base P D) (glueRankPieces_opens P D) (glueRankPiecesLocalIso P D))

/-- Every actual clopen rank datum arises from a global finite locally free
realization, through the canonical simultaneous rank restriction functor. -/
theorem unrankedToRankDecomposition_essSurj (T : Scheme.{u}) :
    (unrankedToRankDecomposition P T).EssSurj where
  mem_essImage D := ⟨.mk (glueRankPieces P D), ⟨glueRankPiecesCounit P D⟩⟩

/-- Lift one independently given fixed-rank piece isomorphism to the
actual unranked restrictions, after identifying the base and opens. -/
private def rankPieceIsoLift {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeTensorStructure T sig}
    {hA : ∀ s, IsFiniteLocallyFreeModule (A.carrier s)}
    {hB : ∀ s, IsFiniteLocallyFreeModule (B.carrier s)}
    {lawsA : SatisfiesSchemeLaws P b A} {lawsB : SatisfiesSchemeLaws P c B}
    {U V : (sig.SortType → ℕ) → T.Opens}
    {closedU : ∀ n, IsClosed (U n : Set T)} {closedV : ∀ n, IsClosed (V n : Set T)}
    {disjointU : Pairwise fun n m => Disjoint (U n) (U m)}
    {disjointV : Pairwise fun n m => Disjoint (V n) (V m)}
    {coverU : (⨆ n, U n) = ⊤} {coverV : (⨆ n, V n) = ⊤}
    {ranksA : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U n).ι).obj (A.carrier s)) (n s)}
    {ranksB : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (V n).ι).obj (B.carrier s)) (n s)}
    (hb : b = c) (hU : U = V) (n : sig.SortType → ℕ)
    (e : (restrictionData P (⟨(Discrete.mk b, A), ⟨hA, lawsA⟩⟩ : UnrankedRealization P T)
        U closedU disjointU coverU ranksA).piece n ≅
      transportRankPiece P
        (restrictionData P (⟨(Discrete.mk b, A), ⟨hA, lawsA⟩⟩ : UnrankedRealization P T)
          U closedU disjointU coverU ranksA)
        (restrictionData P (⟨(Discrete.mk c, B), ⟨hB, lawsB⟩⟩ : UnrankedRealization P T)
          V closedV disjointV coverV ranksB) hb hU n) :
    (unrankedPullback P (U n).ι).obj ⟨(Discrete.mk b, A), ⟨hA, lawsA⟩⟩ ≅
      (unrankedPullback P (U n).ι).obj ⟨(Discrete.mk c, B), ⟨hB, lawsB⟩⟩ := by
  subst c
  subst V
  exact unrankedIsoOfStructure P
    (E := (unrankedPullback P (U n).ι).obj ⟨(Discrete.mk b, A), ⟨hA, lawsA⟩⟩)
    (F := (unrankedPullback P (U n).ι).obj ⟨(Discrete.mk b, B), ⟨hB, lawsB⟩⟩)
    rfl ((ObjectProperty.ι (schemeRealizationProperty P n ((U n).ι ≫ b))).mapIso e)

omit [Finite sig.SortType] in
/-- The piece adaptor retains the independently supplied raw carrier map. -/
private theorem rankPieceIsoLift_onSort_heq {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeTensorStructure T sig}
    {hA : ∀ s, IsFiniteLocallyFreeModule (A.carrier s)}
    {hB : ∀ s, IsFiniteLocallyFreeModule (B.carrier s)}
    {lawsA : SatisfiesSchemeLaws P b A} {lawsB : SatisfiesSchemeLaws P c B}
    {U V : (sig.SortType → ℕ) → T.Opens}
    {closedU : ∀ n, IsClosed (U n : Set T)} {closedV : ∀ n, IsClosed (V n : Set T)}
    {disjointU : Pairwise fun n m => Disjoint (U n) (U m)}
    {disjointV : Pairwise fun n m => Disjoint (V n) (V m)}
    {coverU : (⨆ n, U n) = ⊤} {coverV : (⨆ n, V n) = ⊤}
    {ranksA : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U n).ι).obj (A.carrier s)) (n s)}
    {ranksB : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (V n).ι).obj (B.carrier s)) (n s)}
    (hb : b = c) (hU : U = V) (n : sig.SortType → ℕ)
    (e : (restrictionData P (⟨(Discrete.mk b, A), ⟨hA, lawsA⟩⟩ : UnrankedRealization P T)
        U closedU disjointU coverU ranksA).piece n ≅
      transportRankPiece P
        (restrictionData P (⟨(Discrete.mk b, A), ⟨hA, lawsA⟩⟩ : UnrankedRealization P T)
          U closedU disjointU coverU ranksA)
        (restrictionData P (⟨(Discrete.mk c, B), ⟨hB, lawsB⟩⟩ : UnrankedRealization P T)
          V closedV disjointV coverV ranksB) hb hU n) (s : sig.SortType) :
    HEq (((rankPieceIsoLift P (hA := hA) (hB := hB) (lawsA := lawsA) (lawsB := lawsB)
      (closedU := closedU) (closedV := closedV) (disjointU := disjointU) (disjointV := disjointV)
      (coverU := coverU) (coverV := coverV) (ranksA := ranksA) (ranksB := ranksB)
      hb hU n e).hom.hom.2.onSort s)) (e.hom.hom.onSort s) := by
  subst c
  subst V
  rfl

/-- Fully faithful descent glues compatible local isomorphisms, with the
comparison kept abstract throughout the inverse-image argument. -/
private theorem isoOfFullyFaithfulDescent
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {X : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ X)
    (ff : (F.toDescentData f).FullyFaithful) (A B : F.obj (.mk (op X)))
    (e : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj A ≅
      (F.map (f i).op.toLoc).toFunctor.obj B)
    (comm : ∀ {Y : C} (q : Y ⟶ X) {i j : I} (p : Y ⟶ U i) (r : Y ⟶ U j)
      (hp : p ≫ f i = q) (hr : r ≫ f j = q),
      (F.map p.op.toLoc).toFunctor.map (e i).hom ≫
          ((F.toDescentData f).obj B).hom q p r hp hr =
        ((F.toDescentData f).obj A).hom q p r hp hr ≫
          (F.map r.op.toLoc).toFunctor.map (e j).hom) :
    ∃ g : A ≅ B, ∀ i, (F.map (f i).op.toLoc).toFunctor.mapIso g = e i := by
  let d : (F.toDescentData f).obj A ≅ (F.toDescentData f).obj B :=
    DescentData.isoMk e (by intro Y q i j p r hp hr; exact comm q p r hp hr)
  obtain ⟨g, hg⟩ := ff.isoEquiv.surjective d
  refine ⟨g, fun i => ?_⟩
  apply Iso.ext
  exact congrArg (fun h : (F.toDescentData f).obj A ≅ (F.toDescentData f).obj B =>
    h.hom.hom i) hg

/-- A component isomorphism commutes with a descent datum on the same local lift. -/
private theorem descentSelfIsoComm
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {X : C} {I : Type*} {U : I → C} {f : ∀ i, U i ⟶ X}
    (D E : F.DescentData f) {i : I} (e : D.obj i ≅ E.obj i)
    {Y : C} (q : Y ⟶ X) (p : Y ⟶ U i) (hp : p ≫ f i = q) :
    (F.map p.op.toLoc).toFunctor.map e.hom ≫ E.hom q p p hp hp =
      D.hom q p p hp hp ≫ (F.map p.op.toLoc).toFunctor.map e.hom := by
  rw [D.hom_self q p hp, E.hom_self q p hp]
  simp only [Category.comp_id, Category.id_comp]

/-- On a cover with monic members, isomorphisms glue whenever fibers of
unequal local lifts have unique arrows. The complete overlap calculation
remains over an abstract pseudofunctor. -/
private theorem isoOfCoverWithThinOffDiagonal
    {C : Type*} [Category C] (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat)
    {X : C} {I : Type*} {U : I → C} (f : ∀ i, U i ⟶ X)
    (mono : ∀ i, Mono (f i)) (ff : (F.toDescentData f).FullyFaithful)
    (thin : ∀ {Y : C} (q : Y ⟶ X) {i j : I} (p : Y ⟶ U i) (r : Y ⟶ U j)
      (_hp : p ≫ f i = q) (_hr : r ≫ f j = q),
      i ≠ j → Quiver.IsThin (F.obj (.mk (op Y))))
    (A B : F.obj (.mk (op X)))
    (e : ∀ i, (F.map (f i).op.toLoc).toFunctor.obj A ≅
      (F.map (f i).op.toLoc).toFunctor.obj B) :
    ∃ g : A ≅ B, ∀ i, (F.map (f i).op.toLoc).toFunctor.mapIso g = e i := by
  exact isoOfFullyFaithfulDescent F f ff A B e (by
    intro Y q i j p r hp hr
    by_cases h : i = j
    · subst j
      letI := mono i
      have same : p = r := (cancel_mono (f i)).1 (hp.trans hr.symm)
      subst r
      exact descentSelfIsoComm F ((F.toDescentData f).obj A)
        ((F.toDescentData f).obj B) (e i) q p hp
    · exact @Subsingleton.elim _ (thin q p r hp hr h _ _) _ _)

omit [Finite sig.SortType] in
/-- Independently given local realization isomorphisms glue on the actual
original disjoint cover; no dependent rank-data map enters this core. -/
private theorem unrankedIso_of_partitionCover {T : Scheme.{u}} (D : RankDecompositionData P T)
    (E F : UnrankedRealization P T)
    (localIso : ∀ n, (unrankedPullback P (D.opens n).ι).obj E ≅
      (unrankedPullback P (D.opens n).ι).obj F) :
    ∃ g : E ≅ F, ∀ n, (unrankedPullback P (D.opens n).ι).mapIso g = localIso n := by
  exact isoOfCoverWithThinOffDiagonal (C := Scheme.{u}) (X := T)
    (I := sig.SortType → ℕ) (U := fun n => (D.opens n).toScheme)
    (unrankedStructuresPseudofunctor P) (fun n => (D.opens n).ι)
    (fun n => inferInstanceAs (Mono (D.opens n).ι))
    (RankGluing.fppfRealizationComparison_fullyFaithful P (rankPartitionFppfCover P D))
    (by
      intro Y q n m p r hp hr h
      letI := rankOverlap_isEmpty P D h p r (hp.trans hr.symm)
      change Quiver.IsThin (UnrankedRealization P Y)
      intro A B
      exact ⟨fun f g => emptyUnrankedHom_ext P f g⟩)
    E F localIso

/-- Every piecewise realization isomorphism descends uniquely on the
original disjoint rank cover, so canonical rank restriction is full. -/
theorem unrankedToRankDecomposition_full (T : Scheme.{u}) :
    (unrankedToRankDecomposition P T).Full where
  map_surjective {E F} f := by
    let D := unrankedRankDecomposition P E.of
    let localIso (n : sig.SortType → ℕ) :
        (unrankedPullback P (D.opens n).ι).obj E.of ≅
          (unrankedPullback P (D.opens n).ι).obj F.of :=
      rankPieceIsoLift P (b := E.of.obj.1.as) (c := F.of.obj.1.as) (A := E.of.obj.2) (B := F.of.obj.2)
        (hA := E.of.property.1) (hB := F.of.property.1) (lawsA := E.of.property.2) (lawsB := F.of.property.2)
        (U := locallyFreeRankStratum E.of.obj.2.carrier E.of.property.1)
        (V := locallyFreeRankStratum F.of.obj.2.carrier F.of.property.1)
        (closedU := locallyFreeRankStratum_closed _ _) (closedV := locallyFreeRankStratum_closed _ _)
        (disjointU := locallyFreeRankStratum_disjoint _ _) (disjointV := locallyFreeRankStratum_disjoint _ _)
        (coverU := locallyFreeRankStratum_cover _ _) (coverV := locallyFreeRankStratum_cover _ _)
        (ranksA := locallyFreeRankStratum_rank _ _) (ranksB := locallyFreeRankStratum_rank _ _) f.base_eq f.opens_eq n (f.piece n)
    obtain ⟨g, hg⟩ := unrankedIso_of_partitionCover P D E.of F.of localIso
    refine ⟨⟨g⟩, ?_⟩
    apply RankDecompositionData.Hom.ext
    intro n
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    have hLocal := congrArg (fun i : (unrankedPullback P (D.opens n).ι).obj E.of ≅
        (unrankedPullback P (D.opens n).ι).obj F.of => i.hom.hom.2.onSort s) (hg n)
    exact eq_of_heq ((unrankedToRankDecomposition_map_onSort_heq P ⟨g⟩ n s).trans
      ((heq_of_eq hLocal).trans (rankPieceIsoLift_onSort_heq P (b := E.of.obj.1.as) (c := F.of.obj.1.as) (A := E.of.obj.2) (B := F.of.obj.2)
        (hA := E.of.property.1) (hB := F.of.property.1) (lawsA := E.of.property.2) (lawsB := F.of.property.2)
        (U := locallyFreeRankStratum E.of.obj.2.carrier E.of.property.1)
        (V := locallyFreeRankStratum F.of.obj.2.carrier F.of.property.1)
        (closedU := locallyFreeRankStratum_closed _ _) (closedV := locallyFreeRankStratum_closed _ _)
        (disjointU := locallyFreeRankStratum_disjoint _ _) (disjointV := locallyFreeRankStratum_disjoint _ _)
        (coverU := locallyFreeRankStratum_cover _ _) (coverV := locallyFreeRankStratum_cover _ _)
        (ranksA := locallyFreeRankStratum_rank _ _) (ranksB := locallyFreeRankStratum_rank _ _)
        f.base_eq f.opens_eq n (f.piece n) s)))

/-- Equality of restricted realization isomorphisms is detected by the
actual rank cover and quasi-coherent morphism descent. -/
theorem unrankedToRankDecomposition_faithful (T : Scheme.{u}) :
    (unrankedToRankDecomposition P T).Faithful where
  map_injective {E F} {e f} h := by
    apply CoreHom.ext
    apply Iso.ext
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply SchemeTensorStructure.Hom.ext
      intro s
      apply quasiCoherentMap_eq_of_fppf
        (rankPartitionFppfCover P (unrankedRankDecomposition P E.of))
        (E.of.property.1 s).quasiCoherent (F.of.property.1 s).quasiCoherent
      intro n
      have hc := congr_arg_heq
        (fun m : unrankedRankDecomposition P E.of ⟶ unrankedRankDecomposition P F.of =>
          (m.piece n).hom.hom.onSort s) h
      exact eq_of_heq ((unrankedToRankDecomposition_map_onSort_heq P e n s).symm.trans
        (hc.trans (unrankedToRankDecomposition_map_onSort_heq P f n s)))

/-- The simultaneous clopen rank partition gives the full Chapter 6.4
coproduct equivalence, retaining all actual realization isomorphisms. -/
def unrankedRankDecompositionEquivalence (T : Scheme.{u}) :
    Core (UnrankedRealization P T) ≌ RankDecompositionData P T := by
  letI : (unrankedToRankDecomposition P T).IsEquivalence :=
    ⟨unrankedToRankDecomposition_faithful P T,
      unrankedToRankDecomposition_full P T, unrankedToRankDecomposition_essSurj P T⟩
  exact (unrankedToRankDecomposition P T).asEquivalence

/-- Pull back actual rank data by gluing its carriers and primitive maps,
performing the actual realization pullback, and taking the canonical rank
partition. Implementation notes: this construction uses the proved descent
equivalence; its fibers remain the displayed clopen rank-piece groupoids. -/
def rankDecompositionPullback {T U : Scheme.{u}} (f : U ⟶ T) :
    RankDecompositionData P T ⥤ RankDecompositionData P U :=
  (unrankedRankDecompositionEquivalence P T).inverse ⋙
    (unrankedPullback P f).core ⋙ (unrankedRankDecompositionEquivalence P U).functor

/-- The glued pullback has exactly the inverse-image partition, for every
scheme morphism and every rank vector. -/
theorem rankDecompositionPullback_opens {T U : Scheme.{u}} (f : U ⟶ T)
    (D : RankDecompositionData P T) (n : sig.SortType → ℕ) :
    ((rankDecompositionPullback P f).obj D).opens n = f ⁻¹ᵁ D.opens n := by
  change (unrankedRankDecomposition P ((unrankedPullback P f).obj
    (((unrankedRankDecompositionEquivalence P T).inverse.obj D).of))).opens n = _
  rw [unrankedRankDecomposition_pullback_opens]
  exact congrArg (fun V => f ⁻¹ᵁ V n)
    ((unrankedRankDecompositionEquivalence P T).counitIso.app D).hom.opens_eq

/-- Recover a realization's restriction on any isomorphic displayed rank datum. -/
private def restrictionDataRecoveryIso {T : Scheme.{u}}
    (E : UnrankedRealization P T) (D : RankDecompositionData P T)
    (U : (sig.SortType → ℕ) → T.Opens)
    (closed : ∀ n, IsClosed (U n : Set T))
    (disjoint : Pairwise fun n m => Disjoint (U n) (U m))
    (cover : (⨆ n, U n) = ⊤)
    (ranks : ∀ n s, IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (U n).ι).obj (E.obj.2.carrier s)) (n s))
    (e : restrictionData P E U closed disjoint cover ranks ≅ D) (n : sig.SortType → ℕ) :
    (unrankedPullback P (D.opens n).ι).obj E ≅ rankPieceUnranked P D n := by
  rcases D with ⟨b, V, hc, hd, hv, pieces⟩
  rcases e.hom with ⟨hb, hU, hp⟩
  dsimp at hb hU
  subst b
  subst V
  exact unrankedIsoOfStructure P rfl
    ((ObjectProperty.ι (schemeRealizationProperty P n ((U n).ι ≫ E.obj.1.as))).mapIso (hp n))

/-- The pointwise comparison identifies each original piece with actual restriction. -/
def unrankedRankDecompositionLocalIso {T : Scheme.{u}}
    (E : UnrankedRealization P T) (D : RankDecompositionData P T)
    (e : unrankedRankDecomposition P E ≅ D) (n : sig.SortType → ℕ) :
    (unrankedPullback P (D.opens n).ι).obj E ≅ rankPieceUnranked P D n :=
  restrictionDataRecoveryIso P E D
    (locallyFreeRankStratum E.obj.2.carrier E.property.1)
    (locallyFreeRankStratum_closed _ _) (locallyFreeRankStratum_disjoint _ _)
    (locallyFreeRankStratum_cover _ _) (locallyFreeRankStratum_rank _ _) e n

/-- Pullback retains the composite map from the test scheme to `Spec k`. -/
theorem rankDecompositionPullback_base {T U : Scheme.{u}} (f : U ⟶ T)
    (D : RankDecompositionData P T) :
    ((rankDecompositionPullback P f).obj D).base = f ≫ D.base := by
  change f ≫ (((unrankedRankDecompositionEquivalence P T).inverse.obj D).of.obj.1.as) = _
  exact congrArg (fun b => f ≫ b)
    ((unrankedRankDecompositionEquivalence P T).counitIso.app D).hom.base_eq

/-- The geometric map on each pulled-back stratum is the restriction of the original morphism. -/
def rankDecompositionPullbackToStratum {T U : Scheme.{u}} (f : U ⟶ T)
    (D : RankDecompositionData P T) (n : sig.SortType → ℕ) :
    (((rankDecompositionPullback P f).obj D).opens n).toScheme ⟶ (D.opens n).toScheme :=
  f.resLE (D.opens n) (((rankDecompositionPullback P f).obj D).opens n)
    (le_of_eq (rankDecompositionPullback_opens P f D n))

/-- On every stratum, the transported rank pullback is the actual sheaf realization pullback. -/
def rankDecompositionPullbackPieceIso {T U : Scheme.{u}} (f : U ⟶ T)
    (D : RankDecompositionData P T) (n : sig.SortType → ℕ) :
    rankPieceUnranked P ((rankDecompositionPullback P f).obj D) n ≅
      (unrankedPullback P (rankDecompositionPullbackToStratum P f D n)).obj
        (rankPieceUnranked P D n) := by
  let A := ((unrankedRankDecompositionEquivalence P T).inverse.obj D).of
  let B := (unrankedPullback P f).obj A
  let D' := (rankDecompositionPullback P f).obj D
  let j := rankDecompositionPullbackToStratum P f D n
  have square : j ≫ (D.opens n).ι = (D'.opens n).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f (U := D.opens n) (V := D'.opens n)
      (le_of_eq (rankDecompositionPullback_opens P f D n))
  exact (unrankedRankDecompositionLocalIso P B D' (Iso.refl _) n).symm ≪≫
    (unrankedPullbackComp P f (D'.opens n).ι).app A ≪≫
    eqToIso (congrArg (fun h => (unrankedPullback P h).obj A) square.symm) ≪≫
    ((unrankedPullbackComp P (D.opens n).ι j).app A).symm ≪≫
    (unrankedPullback P j).mapIso
      (unrankedRankDecompositionLocalIso P A D
        ((unrankedRankDecompositionEquivalence P T).counitIso.app D) n)

omit [Finite sig.SortType] in
/-- The stack coproduct has actual clopen rank data as its fibers; restrictions glue and pull back each realization. -/
def rankCoproductPseudofunctor [Finite sig.SortType] : SchemePF.{u} :=
  FiberTransport.pseudofunctor (unrankedRealizationPseudofunctor P)
    (fun T : Scheme.{u}ᵒᵖ => RankDecompositionData P T.unop)
    (fun T => unrankedRankDecompositionEquivalence P T.unop)

omit [Finite sig.SortType] in
/-- The fiber of the coproduct is the displayed groupoid of clopen rank pieces. -/
def rankCoproductFiber [Finite sig.SortType] (T : Scheme.{u}) :
    Fiber (rankCoproductPseudofunctor P) T ≌ RankDecompositionData P T :=
  CategoryTheory.Equivalence.refl

omit [Finite sig.SortType] in
/-- Simultaneous rank restriction is a natural strong equivalence on all test schemes. -/
def rankDecompositionEquivalence [Finite sig.SortType] : Bicategory.Equivalence
    (unrankedRealizationPseudofunctor P) (rankCoproductPseudofunctor P) :=
  FiberTransport.equivalence (unrankedRealizationPseudofunctor P)
    (fun T : Scheme.{u}ᵒᵖ => RankDecompositionData P T.unop)
    (fun T => unrankedRankDecompositionEquivalence P T.unop)

/-- The pseudofunctor restriction is the actual conjugated realization pullback. -/
theorem rankCoproductPseudofunctor_map {T U : Scheme.{u}} (f : U ⟶ T) :
    ((rankCoproductPseudofunctor P).map f.op.toLoc).toFunctor =
      rankDecompositionPullback P f := rfl

/-- The strong comparison on each fiber is the actual simultaneous rank restriction. -/
theorem rankDecompositionEquivalence_hom_app (T : Scheme.{u}) :
    ((rankDecompositionEquivalence P).hom.app (.mk (op T))).toFunctor =
      unrankedToRankDecomposition P T := rfl

end
end SHIGURE.RealizationFamilies.Quotient
