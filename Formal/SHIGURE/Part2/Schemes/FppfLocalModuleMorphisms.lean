import Formal.SHIGURE.Part2.Schemes.FppfLocalModuleIsomorphisms
import Formal.SHIGURE.Part2.Schemes.FppfEpimorphisms

/-! # Descending original local module morphisms

Local maps preserving the original inclusion squares determine an actual global
map of quasi-coherent modules. Pairwise monicity derives compatibility, and
local native epimorphisms give a native global epimorphism.

## Implementation notes

The invertible comparison interface requires local isomorphisms. Here a
morphism of canonical descent data is constructed directly, using cancellation
after the original pairwise composites. The fully faithful fppf comparison
then recovers the global map without any effectivity or compatibility input.
-/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe t u v a b

/-- A natural isomorphism transports monicity of one specified image map;
no functor-wide preservation of monomorphisms is needed. -/
private theorem monoMapOfComparison {C D : Type*} [Category C] [Category D]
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
    (e : ∀ i, (G.map (f i).op.toLoc).toFunctor.obj M ⟶
      (G.map (f i).op.toLoc).toFunctor.obj N)
    (localIncl : ∀ i, e i ≫ (G.map (f i).op.toLoc).toFunctor.map n =
      (G.map (f i).op.toLoc).toFunctor.map m)
    (pairMono : ∀ i j, Mono
      ((G.map (pullback.snd (f i) (f j) ≫ f j).op.toLoc).toFunctor.map n))

include localIncl pairMono

/-- The original inclusion squares commute on an actual pairwise pullback.
The needed iterated monicity follows from the original composite monicity. -/
private theorem localMap_pairwise_comm (i j : ι) :
    (G.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (e i) ≫
        (descentOverlapIso ((G.toDescentData f).obj N) i j).hom =
      (descentOverlapIso ((G.toDescentData f).obj M) i j).hom ≫
        (G.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (e j) := by
  let A := (G.map (f j).op.toLoc).toFunctor
  let P := (G.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor
  let Q := (G.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor
  letI := pairMono i j
  haveI : Mono (Q.map (A.map n)) :=
    monoMapOfComparison (Cat.Hom.toNatIso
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
  change (P.map (e i) ≫ _) ≫ Q.map (A.map n) =
    (_ ≫ Q.map (e j)) ≫ Q.map (A.map n)
  simp only [Category.assoc]
  rw [← hn, ← P.map_comp_assoc, localIncl i, hm, ← Q.map_comp, localIncl j]

/-- The derived pairwise squares give a genuine morphism of canonical descent
 data on all tests, retaining the original local maps as components. -/
private def localDescentMap : (G.toDescentData f).obj M ⟶ (G.toDescentData f).obj N where
  hom := e
  comm := by
    intro Y q i j p r hp hr
    exact descentHom_comm_of_pullbacks (F := G)
      (D₁ := (G.toDescentData f).obj M) (D₂ := (G.toDescentData f).obj N)
      (fun i j => IsPullback.of_hasPullback (f i) (f j)) e
      (localMap_pairwise_comm G f M N C m n e localIncl pairMono) q p r hp hr

/-- The canonical descent morphism preserves the original inclusion square. -/
private theorem localDescentMap_inclusion :
    localDescentMap G f M N C m n e localIncl pairMono ≫
      (G.toDescentData f).map n = (G.toDescentData f).map m := by
  apply DescentData.hom_ext
  intro i
  exact localIncl i

/-- Fully faithful descent recovers the global morphism from the actual local
maps after their compatibility has been proved by cancellation. -/
private def localMapOfFullyFaithful (ff : (G.toDescentData f).FullyFaithful) : M ⟶ N :=
  ff.preimage (localDescentMap G f M N C m n e localIncl pairMono)

/-- The recovered global map preserves the original inclusion by faithfulness. -/
private theorem localMapOfFullyFaithful_inclusion (ff : (G.toDescentData f).FullyFaithful) :
    localMapOfFullyFaithful G f M N C m n e localIncl pairMono ff ≫ n = m := by
  apply ff.map_injective
  rw [Functor.map_comp]
  exact (congrArg (· ≫ (G.toDescentData f).map n)
    (ff.map_preimage (localDescentMap G f M N C m n e localIncl pairMono))).trans
      (localDescentMap_inclusion G f M N C m n e localIncl pairMono)

/-- Pullback recovers each original local map through the map-preimage identity. -/
private theorem localMapOfFullyFaithful_component (ff : (G.toDescentData f).FullyFaithful)
    (i : ι) :
    (G.map (f i).op.toLoc).toFunctor.map
      (localMapOfFullyFaithful G f M N C m n e localIncl pairMono ff) = e i :=
  congrArg (fun h : (G.toDescentData f).obj M ⟶ (G.toDescentData f).obj N => h.hom i)
    (ff.map_preimage (localDescentMap G f M N C m n e localIncl pairMono))

end Generic

/-- The actual quasi-coherent module pseudofunctor used in fppf descent. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

variable {X : Scheme.{u}} (cover : FppfCover.{u,u} X)
    (M N C : Q.obj (.mk (op X))) (m : M ⟶ C) (n : N ⟶ C)
    (e : ∀ i, (Q.map (cover.f i).op.toLoc).toFunctor.obj M ⟶
      (Q.map (cover.f i).op.toLoc).toFunctor.obj N)
    (localIncl : ∀ i, e i ≫ (Q.map (cover.f i).op.toLoc).toFunctor.map n =
      (Q.map (cover.f i).op.toLoc).toFunctor.map m)
    (pairMono : ∀ i j, Mono
      ((Q.map (pullback.snd (cover.f i) (cover.f j) ≫ cover.f j).op.toLoc).toFunctor.map n))

/-- Original local inclusion squares and pairwise composite monicity determine
an actual global module map, without local invertibility or effectivity input. -/
def fppfLocalModuleMap : M ⟶ N :=
  localMapOfFullyFaithful Q cover.f M N C m n e localIncl pairMono
    (fppfModuleComparison_fullyFaithful cover)

/-- The constructed global morphism preserves the original inclusion. -/
theorem fppfLocalModuleMap_inclusion :
    fppfLocalModuleMap cover M N C m n e localIncl pairMono ≫ n = m :=
  localMapOfFullyFaithful_inclusion Q cover.f M N C m n e localIncl pairMono
    (fppfModuleComparison_fullyFaithful cover)

/-- Each actual local map is the pullback of the constructed global morphism. -/
theorem fppfLocalModuleMap_component (i : cover.I₀) :
    (Q.map (cover.f i).op.toLoc).toFunctor.map
      (fppfLocalModuleMap cover M N C m n e localIncl pairMono) = e i :=
  localMapOfFullyFaithful_component Q cover.f M N C m n e localIncl pairMono
    (fppfModuleComparison_fullyFaithful cover) i

/-- Native epimorphisms on the original fppf cover give a native global
 epimorphism. The actual local readouts discharge the descent criterion. -/
theorem fppfLocalModuleMap_epi (localEpi : ∀ i, Epi (e i).hom) :
    Epi (fppfLocalModuleMap cover M N C m n e localIncl pairMono).hom := by
  apply epi_of_fppfModulePullbacks _ M.property N.property cover
  intro i
  have equal := congrArg
    (fun h : (Q.map (cover.f i).op.toLoc).toFunctor.obj M ⟶
      (Q.map (cover.f i).op.toLoc).toFunctor.obj N => h.hom)
    (fppfLocalModuleMap_component cover M N C m n e localIncl pairMono i)
  change (Scheme.Modules.pullback (cover.f i)).map
      (fppfLocalModuleMap cover M N C m n e localIncl pairMono).hom = (e i).hom at equal
  rw [equal]
  exact localEpi i

end SHIGURE.SchemeDescent
