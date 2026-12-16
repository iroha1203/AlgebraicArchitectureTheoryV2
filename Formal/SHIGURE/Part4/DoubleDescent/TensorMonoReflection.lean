import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoFlat

/-!
# Reflection of quasi-coherent inclusions by fppf covers

For Theorem 10.3, base change the original cover to each affine chart.
Faithfulness detects monicity in the quasi-coherent fiber there. The
affine section test then gives cancellation against arbitrary module sheaves.
-/

noncomputable section
namespace SHIGURE.TensorMono
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
universe u v

/-- The quasi-coherent fibers and pullbacks of Setting 10.1. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Cancellation in the descent category can be checked componentwise
for the arbitrary index universe of the cover in Setting 10.1. -/
private theorem descent_mono {X : Scheme.{u}} (U : FppfCover.{u,v} X)
    {D E : FppfModuleDescentData U} (d : D ⟶ E) (h : ∀ i, Mono (d.hom i)) :
    Mono d := by
  constructor
  intro Z a b e
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  letI := h i
  exact (cancel_mono (d.hom i)).mp (congrArg (fun m => m.hom i) e)

/-- Naturality of the base-change comparison transports monicity of
one arrow, so no general preservation assumption on the functors is needed. -/
private theorem mono_map_of_comparison {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {A B : C} (j : A ⟶ B) (h : Mono (F.map j)) :
    Mono (G.map j) := by
  haveI : Mono (G.map j ≫ e.inv.app B) := by
    rw [e.inv.naturality j]
    infer_instance
  exact mono_of_mono _ (e.inv.app B)

/-- Write the maps of both composite functors componentwise before
specializing the square to the base change of descent data. -/
private theorem reflect_square {A B C D : Type*}
    [Category A] [Category B] [Category C] [Category D]
    {F : A ⥤ B} {G : B ⥤ D} {H : A ⥤ C} {K : C ⥤ D} [K.Faithful]
    (e : F ⋙ G ≅ H ⋙ K) {S T : A} (j : S ⟶ T) (h : Mono (G.map (F.map j))) :
    Mono (H.map j) :=
  K.mono_of_mono_map (mono_map_of_comparison e j h)

/-- On a flat test, each local inclusion in Theorem 10.3 pulls back to
an inclusion over the corresponding component of the base-changed cover. -/
private theorem flat_component_mono {X Y : Scheme.{u}} (U : FppfCover.{u,v} X)
    {M N : Q.obj (.mk (op X))} (j : M ⟶ N) (f : Y ⟶ X) [Flat f]
    (i : (U.pullback₁ f).I₀) (h : Mono ((Scheme.Modules.pullback (U.f i)).map j.hom)) :
    Mono (((fppfDescentBaseChange U f).map ((fppfModuleComparison U).map j)).hom i) := by
  haveI : Flat (U.pullbackHom f i) := by
    change Flat (Limits.pullback.snd f (U.f i))
    infer_instance
  have hM : IsQuasiCoherentModule (X := X) M.obj := M.property
  have hN : IsQuasiCoherentModule (X := X) N.obj := N.property
  refine (quasiCoherentModulesProperty.prop (.mk (op ((U.pullback₁ f).X i)))).ι.mono_of_mono_map ?_
  exact flat_mono (U.pullbackHom f i) (hM.pullback (f := U.f i)) (hN.pullback (f := U.f i))
    ((Scheme.Modules.pullback (U.f i)).map j.hom)

/-- The comparison on the pulled-back fppf cover reflects monicity
in the quasi-coherent fiber over any flat test in Theorem 10.3. -/
private theorem flat_test_mono {X Y : Scheme.{u}} (U : FppfCover.{u,v} X)
    {M N : Q.obj (.mk (op X))} (j : M ⟶ N) (f : Y ⟶ X) [Flat f]
    (h : ∀ i, Mono ((Scheme.Modules.pullback (U.f i)).map j.hom)) :
    Mono ((Q.map f.op.toLoc).toFunctor.map j) := by
  have hm := descent_mono (U.pullback₁ f)
    ((fppfDescentBaseChange U f).map ((fppfModuleComparison U).map j))
    (fun i => flat_component_mono U j f i (h i))
  letI := (fppfModuleComparison_fullyFaithful (U.pullback₁ f)).faithful
  exact reflect_square (fppfComparisonBaseChange U f) j hm

/-- Theorem 10.3, tensor relations and partial domains. For the
quasi-coherent modules of Setting 10.1, the original fppf family
preserves and reflects inclusions of module sheaves. -/
theorem mono_iff {X : Scheme.{u}} {M N : X.Modules} (U : FppfCover.{u,v} X)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (j : M ⟶ N) :
    Mono j ↔ ∀ i, Mono ((Scheme.Modules.pullback (U.f i)).map j) := by
  constructor
  · intro hj i
    letI : Flat (U.f i) := (U.map_prop i).1
    exact flat_mono (U.f i) hM hN j
  · intro h
    let M' : Q.obj (.mk (op X)) := ⟨M, hM⟩
    let N' : Q.obj (.mk (op X)) := ⟨N, hN⟩
    let j' : M' ⟶ N' := ObjectProperty.homMk j
    exact affineLocal_monoUnderlying j' (fun V => flat_test_mono U j' V.property.fromSpec h)

end SHIGURE.TensorMono
