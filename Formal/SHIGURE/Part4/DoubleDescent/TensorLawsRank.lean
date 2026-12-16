import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsModels
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeDescent

/-!
# Finite local freeness and rank in tensor descent (Theorem 10.3)

Test the two conditions separately at each sort of a quasi-coherent
structure from Setting 10.1. For finite local freeness alone the rank
may vary. In both cases the chart isomorphisms compare the recovered
carriers with the original objects of Definition 10.2.
-/

noncomputable section
namespace SHIGURE.TensorLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorCover
universe u v
variable {sig : Signature.{u}} {X : Scheme.{u}}

/-- Project a tensor isomorphism to the module isomorphism used to transport
the carrier conditions of Theorem 10.3. -/
def carrierIsoOfIso {A B : QuasiCoherentSchemeTensorStructure X sig}
    (e : A ≅ B) (s : sig.SortType) : A.obj.carrier s ≅ B.obj.carrier s :=
  (ObjectProperty.ι _).mapIso ((TensorCover.carrierFunctor (sig := sig) X s).mapIso e)

variable (U : FppfCover.{u,v} X)

/-- Theorem 10.3, finite local freeness on the given fppf cover.
For reflection, a chart through each point supplies a cover indexed
in the universe required by the module theorem of Part II. -/
theorem finiteLocallyFree_iff (A : QuasiCoherentSchemeTensorStructure X sig)
    (s : sig.SortType) :
    IsFiniteLocallyFreeModule (A.obj.carrier s) ↔
      ∀ i, IsFiniteLocallyFreeModule ((schemeStructurePullback (U.f i) A).obj.carrier s) := by
  refine ⟨fun h i => h.pullback (f := U.f i), fun h => ?_⟩
  let small : FppfCover.{u,u} X := {
    I₀ := X
    X x := U.X (U.idx x)
    f x := U.f (U.idx x)
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun x => ⟨x, U.covers x⟩, fun x => U.map_prop (U.idx x)⟩ }
  exact isFiniteLocallyFreeModule_of_fppfCover small (A.property s) (fun x => h (U.idx x))

/-- Theorem 10.3, the prescribed rank condition of Lemma B.5 on a
single tensor carrier. Quasi-coherence comes from Setting 10.1. -/
theorem rank_iff (A : QuasiCoherentSchemeTensorStructure X sig)
    (s : sig.SortType) (n : ℕ) :
    IsFiniteLocallyFreeOfRank (A.obj.carrier s) n ↔
      ∀ i, IsFiniteLocallyFreeOfRank ((schemeStructurePullback (U.f i) A).obj.carrier s) n :=
  isFiniteLocallyFreeOfRank_iff_fppfCover U (A.property s)

variable (D : CoeffPairs.Data (models sig) U.f)

/-- Theorem 10.3, finite local freeness of the actual tensor structure
recovered from the pairwise datum, allowing ranks to vary. -/
theorem global_finiteLocallyFree_iff (s : sig.SortType) :
    IsFiniteLocallyFreeModule
        ((TensorCover.global U ((CoeffPairs.extend (models sig) U.f).obj D)).obj.carrier s) ↔
      ∀ i, IsFiniteLocallyFreeModule ((D.obj i).obj.carrier s) := by
  let T := (CoeffPairs.extend (models sig) U.f).obj D
  refine (finiteLocallyFree_iff U (TensorCover.global U T) s).trans (forall_congr' fun i => ?_)
  let e := carrierIsoOfIso (TensorCover.chart U T i) s
  exact ⟨fun h => h.ofIso e, fun h => h.ofIso e.symm⟩

/-- Theorem 10.3, the recovered tensor structure has prescribed rank
at a sort precisely when the original local carriers have that rank. -/
theorem global_rank_iff (s : sig.SortType) (n : ℕ) :
    IsFiniteLocallyFreeOfRank
        ((TensorCover.global U ((CoeffPairs.extend (models sig) U.f).obj D)).obj.carrier s) n ↔
      ∀ i, IsFiniteLocallyFreeOfRank ((D.obj i).obj.carrier s) n := by
  let T := (CoeffPairs.extend (models sig) U.f).obj D
  refine (rank_iff U (TensorCover.global U T) s n).trans (forall_congr' fun i => ?_)
  let e := carrierIsoOfIso (TensorCover.chart U T i) s
  exact ⟨fun h => h.ofIso e, fun h => h.ofIso e.symm⟩

end SHIGURE.TensorLaws
