import Formal.SHIGURE.Part2.Schemes.DescentComparisons
import Formal.SHIGURE.Part2.Schemes.FppfGlobalFromAffineSingleton

/-! # Global module comparisons from original local source isomorphisms

Local isomorphisms preserving the original inclusions determine a global
isomorphism of quasi-coherent modules. Monicity is needed only after pullback
to the actual pairwise composites of the original covering family.

## Implementation notes

The compatibility calculation is proved for an arbitrary pseudofunctor.
Composition comparisons transport the given pairwise monicity to the iterated
pullback. Cancellation then derives the canonical descent square. The actual
fppf fully faithful comparison recovers the global source isomorphism.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe t u v a b

/-- A natural isomorphism transports monicity of the image of an ordinary
map, without requiring either functor to preserve all monomorphisms. -/
private theorem monoMap_of_natIso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ≅ G) {N P : C} (n : N ⟶ P) [Mono (F.map n)] :
    Mono (G.map n) := by
  constructor
  intro Z p q equal
  apply (cancel_mono (α.inv.app N)).1
  apply (cancel_mono (F.map n)).1
  simpa only [Category.assoc, α.inv.naturality n] using
    congrArg (· ≫ α.inv.app P) equal

section Generic
variable {B : Type u} [Category.{v} B] [HasPullbacks B]
    (G : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{a,b})
    {X : B} {ι : Type t} {U : ι → B} (f : ∀ i, U i ⟶ X)
    (M N C : G.obj (.mk (op X))) (m : M ⟶ C) (n : N ⟶ C)
    (e : ∀ i, (G.map (f i).op.toLoc).toFunctor.obj M ≅
      (G.map (f i).op.toLoc).toFunctor.obj N)
    (localIncl : ∀ i, (e i).hom ≫ (G.map (f i).op.toLoc).toFunctor.map n =
      (G.map (f i).op.toLoc).toFunctor.map m)
    (pairMono : ∀ i j, Mono
      ((G.map (pullback.snd (f i) (f j) ≫ f j).op.toLoc).toFunctor.map n))

include localIncl pairMono

/-- Original local inclusion squares imply the canonical comparison square
on an actual pairwise pullback. Only the original composite inclusion is
assumed monic; its iterated form follows from the pseudofunctor comparison. -/
private theorem localIso_pairwise_comm (i j : ι) :
    (G.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (e i).hom ≫
        (descentOverlapIso ((G.toDescentData f).obj N) i j).hom =
      (descentOverlapIso ((G.toDescentData f).obj M) i j).hom ≫
        (G.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (e j).hom := by
  let A := (G.map (f j).op.toLoc).toFunctor
  let P := (G.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor
  let Q := (G.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor
  letI := pairMono i j
  haveI : Mono (Q.map (A.map n)) :=
    monoMap_of_natIso (Cat.Hom.toNatIso
      (G.mapComp' (f j).op.toLoc (pullback.snd (f i) (f j)).op.toLoc
        (pullback.snd (f i) (f j) ≫ f j).op.toLoc rfl)) n
  apply (cancel_mono (Q.map (A.map n))).1
  have hn : P.map ((G.map (f i).op.toLoc).toFunctor.map n) ≫
      (descentOverlapIso ((G.toDescentData f).obj C) i j).hom =
      (descentOverlapIso ((G.toDescentData f).obj N) i j).hom ≫ Q.map (A.map n) :=
    ((G.toDescentData f).map n).comm
    (pullback.fst (f i) (f j) ≫ f i)
    (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) rfl pullback.condition.symm
  have hm : P.map ((G.map (f i).op.toLoc).toFunctor.map m) ≫
      (descentOverlapIso ((G.toDescentData f).obj C) i j).hom =
      (descentOverlapIso ((G.toDescentData f).obj M) i j).hom ≫ Q.map (A.map m) :=
    ((G.toDescentData f).map m).comm
    (pullback.fst (f i) (f j) ≫ f i)
    (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) rfl pullback.condition.symm
  change (P.map (e i).hom ≫ _) ≫ Q.map (A.map n) =
    (_ ≫ Q.map (e j).hom) ≫ Q.map (A.map n)
  simp only [Category.assoc]
  rw [← hn, ← P.map_comp_assoc, localIncl i, hm, ← Q.map_comp, localIncl j]

/-- The actual pairwise cancellation squares extend to all tests and form
an isomorphism of the canonical descent data, retaining every local source. -/
private def localDescentIso : (G.toDescentData f).obj M ≅ (G.toDescentData f).obj N :=
  DescentData.isoMk e (by
    intro Y q i j p r hp hr
    exact descentHom_comm_of_pullbacks (F := G)
      (D₁ := (G.toDescentData f).obj M) (D₂ := (G.toDescentData f).obj N)
      (fun i j => IsPullback.of_hasPullback (f i) (f j)) (fun i => (e i).hom)
      (localIso_pairwise_comm G f M N C m n e localIncl pairMono) q p r hp hr)

/-- The canonical descent isomorphism preserves the original inclusion,
because its chart components are exactly the given local isomorphisms. -/
private theorem localDescentIso_hom_inclusion :
    (localDescentIso G f M N C m n e localIncl pairMono).hom ≫
        (G.toDescentData f).map n = (G.toDescentData f).map m := by
  apply DescentData.hom_ext
  intro i
  exact localIncl i

/-- Fully faithful descent recovers an actual global source isomorphism
from the canonical descent isomorphism constructed by pairwise cancellation. -/
private def localIsoOfFullyFaithful (ff : (G.toDescentData f).FullyFaithful) : M ≅ N :=
  ff.preimageIso (localDescentIso G f M N C m n e localIncl pairMono)

/-- The recovered global isomorphism preserves the original global inclusion.
This follows from faithfulness and the proved descent-level inclusion square. -/
private theorem localIsoOfFullyFaithful_hom_inclusion (ff : (G.toDescentData f).FullyFaithful) :
    (localIsoOfFullyFaithful G f M N C m n e localIncl pairMono ff).hom ≫ n = m := by
  apply ff.map_injective
  rw [Functor.map_comp]
  exact (congrArg (· ≫ (G.toDescentData f).map n)
    (ff.map_preimage (localDescentIso G f M N C m n e localIncl pairMono).hom)).trans
      (localDescentIso_hom_inclusion G f M N C m n e localIncl pairMono)

/-- The actual pullback of the recovered global comparison is the originally
given local comparison, by the fully faithful map-preimage equation. -/
private theorem localIsoOfFullyFaithful_hom_component (ff : (G.toDescentData f).FullyFaithful)
    (i : ι) :
    (G.map (f i).op.toLoc).toFunctor.map
        (localIsoOfFullyFaithful G f M N C m n e localIncl pairMono ff).hom = (e i).hom :=
  congrArg (fun h : (G.toDescentData f).obj M ⟶ (G.toDescentData f).obj N => h.hom i)
    (ff.map_preimage (localDescentIso G f M N C m n e localIncl pairMono).hom)

end Generic

/-- The actual quasi-coherent module pseudofunctor used for fppf descent. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

variable {X : Scheme.{u}} (cover : FppfCover.{u,u} X)
    (M N C : Q.obj (.mk (op X))) (m : M ⟶ C) (n : N ⟶ C)
    (e : ∀ i, (Q.map (cover.f i).op.toLoc).toFunctor.obj M ≅
      (Q.map (cover.f i).op.toLoc).toFunctor.obj N)
    (localIncl : ∀ i, (e i).hom ≫ (Q.map (cover.f i).op.toLoc).toFunctor.map n =
      (Q.map (cover.f i).op.toLoc).toFunctor.map m)
    (pairMono : ∀ i j, Mono
      ((Q.map (pullback.snd (cover.f i) (cover.f j) ≫ cover.f j).op.toLoc).toFunctor.map n))

/-- Original fppf-local source isomorphisms preserving their inclusions give
the actual global source isomorphism. Pairwise monicity alone derives descent
compatibility; fully faithful fppf descent is supplied by the existing theorem. -/
def fppfLocalModuleIso : M ≅ N :=
  localIsoOfFullyFaithful Q cover.f M N C m n e localIncl pairMono
    (fppfModuleComparison_fullyFaithful cover)

/-- The actual global fppf comparison preserves the original inclusion map. -/
theorem fppfLocalModuleIso_hom_inclusion :
    (fppfLocalModuleIso cover M N C m n e localIncl pairMono).hom ≫ n = m :=
  localIsoOfFullyFaithful_hom_inclusion Q cover.f M N C m n e localIncl pairMono
    (fppfModuleComparison_fullyFaithful cover)

/-- Every actual local source comparison is recovered by pullback of the
constructed global fppf isomorphism. -/
theorem fppfLocalModuleIso_hom_component (i : cover.I₀) :
    (Q.map (cover.f i).op.toLoc).toFunctor.map
        (fppfLocalModuleIso cover M N C m n e localIncl pairMono).hom = (e i).hom :=
  localIsoOfFullyFaithful_hom_component Q cover.f M N C m n e localIncl pairMono
    (fppfModuleComparison_fullyFaithful cover) i

end SHIGURE.SchemeDescent
