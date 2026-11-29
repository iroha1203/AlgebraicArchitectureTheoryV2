import Formal.SHIGURE.Part2.StackQuantities.FreeFppfSetModulePullbackNaturality

/-! # Global pullback naturality of free modules on locally split fppf set sheaves -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
universe u

/-- The pseudofunctor of quasi-coherent module sheaves supplies the descent and pullback comparisons used below. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Forgetting quasi-coherence after pulling back a morphism gives its ordinary module-sheaf pullback. -/
private theorem qcPullbackMap_ι {T U : Scheme.{u}} (f : U ⟶ T)
    {M N : Q.obj (.mk (op T))} (m : M ⟶ N) :
    (ObjectProperty.ι _).map ((Q.map f.op.toLoc).toFunctor.map m) =
      (Scheme.Modules.pullback f).map ((ObjectProperty.ι _).map m) := rfl

/-- Forgetting quasi-coherence commutes with pulling back an isomorphism, including its inverse. -/
private theorem qcPullbackMapIso_ι {T U : Scheme.{u}} (f : U ⟶ T)
    {M N : Q.obj (.mk (op T))} (e : M ≅ N) :
    (ObjectProperty.ι _).mapIso ((Q.map f.op.toLoc).toFunctor.mapIso e) =
      (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso e) := rfl

/-- Two successive functors send the forward map of a composite isomorphism to the composite of the two mapped forward maps. -/
private theorem functor_comp_map_iso_comp {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {X Y Z : C} (a : X ≅ Y) (b : Y ≅ Z) :
    G.map (F.map (a ≪≫ b).hom) = G.map (F.map a.hom) ≫ G.map (F.map b.hom) := by
  rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]

/-- An isomorphism square of quasi-coherent modules commutes when its underlying module maps commute on an fppf cover. -/
private theorem qcPullbackIso_square_of_local {T T' : Scheme.{u}} (f : T' ⟶ T)
    (cover : FppfCover.{u,u} T') {M N : Q.obj (.mk (op T))}
    {M' N' : Q.obj (.mk (op T'))} (a : M ≅ N)
    (b : (Q.map f.op.toLoc).toFunctor.obj N ≅ N')
    (c : (Q.map f.op.toLoc).toFunctor.obj M ≅ M') (d : M' ≅ N')
    (h : ∀ i, (Scheme.Modules.pullback (cover.f i)).map
        ((Scheme.Modules.pullback f).map a.hom.hom) ≫
        (Scheme.Modules.pullback (cover.f i)).map b.hom.hom =
      (Scheme.Modules.pullback (cover.f i)).map c.hom.hom ≫
        (Scheme.Modules.pullback (cover.f i)).map d.hom.hom) :
    (Q.map f.op.toLoc).toFunctor.mapIso a ≪≫ b = c ≪≫ d := by
  apply Iso.ext
  apply fppfModule_hom_ext cover
  intro i
  apply ObjectProperty.hom_ext
  have hmapL := functor_comp_map_iso_comp
    (Q.map (cover.f i).op.toLoc).toFunctor (ObjectProperty.ι _)
    ((Q.map f.op.toLoc).toFunctor.mapIso a) b
  have hmapR := functor_comp_map_iso_comp
    (Q.map (cover.f i).op.toLoc).toFunctor (ObjectProperty.ι _) c d
  conv_rhs at hmapL =>
    rw [qcPullbackMap_ι (cover.f i), qcPullbackMap_ι (cover.f i)]
    simp only [CategoryTheory.Functor.mapIso_hom]
    rw [qcPullbackMap_ι f]
  conv_rhs at hmapR =>
    rw [qcPullbackMap_ι (cover.f i), qcPullbackMap_ι (cover.f i)]
  exact hmapL.trans ((h i).trans hmapR.symm)


/-- A cover carrying lifts to both splitting covers promotes the local pullback squares to a global square of descended isomorphisms. -/
private theorem FppfSetSplitting.descendedIso_pullback_of_cover
    {T T' : Scheme.{u}} {D D' : FppfSetCarrier T}
    (s : FppfSetSplitting D) (t : FppfSetSplitting D') (e : D ≅ D') (f : T' ⟶ T)
    (cover : FppfCover.{u,u} T') (si : cover.I₀ → s.cover.I₀) (ti : cover.I₀ → t.cover.I₀)
    (a : ∀ z, cover.X z ⟶ (s.cover.pullback₁ f).X (si z))
    (b : ∀ z, cover.X z ⟶ (t.cover.pullback₁ f).X (ti z))
    (ha : ∀ z, a z ≫ (s.cover.pullback₁ f).f (si z) = cover.f z)
    (hb : ∀ z, b z ≫ (t.cover.pullback₁ f).f (ti z) = cover.f z) :
    (Q.map f.op.toLoc).toFunctor.mapIso (s.descendedIso t e) ≪≫ t.descendedPullbackIso f =
      s.descendedPullbackIso f ≪≫ (s.pullback f).descendedIso (t.pullback f)
        ((fppfTopology.overMapPullback (Type u) f).mapIso e) := by
  apply qcPullbackIso_square_of_local f cover
  intro z
  exact s.descendedIso_pullback_local t e f (cover.f z) (si z) (ti z) (a z) (b z) (ha z) (hb z)

/-- The common refinement of the two pulled splitting covers proves pullback naturality of their descended comparison. -/
private theorem FppfSetSplitting.descendedIso_pullback_qc {T T' : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (e : D ≅ D') (f : T' ⟶ T) :
    (Q.map f.op.toLoc).toFunctor.mapIso (s.descendedIso t e) ≪≫ t.descendedPullbackIso f =
      s.descendedPullbackIso f ≪≫ (s.pullback f).descendedIso (t.pullback f)
        ((fppfTopology.overMapPullback (Type u) f).mapIso e) := by
  exact s.descendedIso_pullback_of_cover t e f
    (fppfCommonCover (s.cover.pullback₁ f) (t.cover.pullback₁ f))
    (fppfCommonCoverFst (s.cover.pullback₁ f) (t.cover.pullback₁ f)).s₀
    (fppfCommonCoverSnd (s.cover.pullback₁ f) (t.cover.pullback₁ f)).s₀
    (fppfCommonCoverFst (s.cover.pullback₁ f) (t.cover.pullback₁ f)).h₀
    (fppfCommonCoverSnd (s.cover.pullback₁ f) (t.cover.pullback₁ f)).h₀
    (fppfCommonCoverFst (s.cover.pullback₁ f) (t.cover.pullback₁ f)).w₀
    (fppfCommonCoverSnd (s.cover.pullback₁ f) (t.cover.pullback₁ f)).w₀

/-- Forget quasi-coherence in a pullback square and identify the resulting square with ordinary module-sheaf pullback. -/
private theorem qcSquare_to_modules {T T' : Scheme.{u}} (f : T' ⟶ T)
    {M N : Q.obj (.mk (op T))} {M' N' : Q.obj (.mk (op T'))}
    (a : M ≅ N) (b : (Q.map f.op.toLoc).toFunctor.obj N ≅ N')
    (c : (Q.map f.op.toLoc).toFunctor.obj M ≅ M') (d : M' ≅ N')
    (h : (Q.map f.op.toLoc).toFunctor.mapIso a ≪≫ b = c ≪≫ d) :
    (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso a) ≪≫
        (ObjectProperty.ι _).mapIso b =
      (ObjectProperty.ι _).mapIso c ≪≫ (ObjectProperty.ι _).mapIso d := by
  have mapped := congrArg ((ObjectProperty.ι _).mapIso) h
  simpa only [CategoryTheory.Functor.mapIso_trans, qcPullbackMapIso_ι] using mapped

/-- Actual descended comparisons are natural under arbitrary scheme pullback,
with the equality stated in the ordinary category of module sheaves. -/
theorem FppfSetSplitting.descendedIso_pullback {T T' : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (e : D ≅ D') (f : T' ⟶ T) :
    (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso (s.descendedIso t e)) ≪≫
        (ObjectProperty.ι _).mapIso (t.descendedPullbackIso f) =
      (ObjectProperty.ι _).mapIso (s.descendedPullbackIso f) ≪≫
        (ObjectProperty.ι _).mapIso ((s.pullback f).descendedIso (t.pullback f)
          ((fppfTopology.overMapPullback (Type u) f).mapIso e)) := by
  exact qcSquare_to_modules f _ _ _ _ (s.descendedIso_pullback_qc t e f)

/-- Append a comparison to a commutative isomorphism square and replace its final path by an equal two-step factorization. -/
private theorem iso_append_square {C : Type*} [Category C]
    {A B D E G H : C} (a : A ≅ B) (b : B ≅ D) (c : A ≅ E) (d : E ≅ D)
    (k : D ≅ G) (e : E ≅ H) (f : H ≅ G) (z : E ≅ G)
    (h : a ≪≫ b = c ≪≫ d) (hd : d ≪≫ k = z) (he : e ≪≫ f = z) :
    (a ≪≫ b) ≪≫ k = c ≪≫ e ≪≫ f := by
  rw [h, Iso.trans_assoc, hd, ← he]

/-- Pullback naturality remains valid after replacing the pulled splittings by arbitrary chosen splittings of the same set sheaves. -/
private theorem descendedIso_pullback_comparison {T T' : Scheme.{u}}
    {D D' : FppfSetCarrier T} (s : FppfSetSplitting D) (t : FppfSetSplitting D')
    (e : D ≅ D') (f : T' ⟶ T)
    (c : FppfSetSplitting ((fppfTopology.overMapPullback (Type u) f).obj D))
    (d : FppfSetSplitting ((fppfTopology.overMapPullback (Type u) f).obj D')) :
    ((Q.map f.op.toLoc).toFunctor.mapIso (s.descendedIso t e) ≪≫ t.descendedPullbackIso f) ≪≫
        (t.pullback f).descendedIso d (Iso.refl _) =
      s.descendedPullbackIso f ≪≫ (s.pullback f).descendedIso c (Iso.refl _) ≪≫
        c.descendedIso d ((fppfTopology.overMapPullback (Type u) f).mapIso e) := by
  have hd := (s.pullback f).descendedIso_comp (t.pullback f) d
    ((fppfTopology.overMapPullback (Type u) f).mapIso e) (Iso.refl _)
  have he := (s.pullback f).descendedIso_comp c d (Iso.refl _)
    ((fppfTopology.overMapPullback (Type u) f).mapIso e)
  simp only [Iso.trans_refl] at hd
  simp only [Iso.refl_trans] at he
  exact iso_append_square _ _ _ _ _ _ _ _ (s.descendedIso_pullback_qc t e f) hd he

/-- Forget quasi-coherence in a pullback square whose two sides include additional chosen-splitting comparisons. -/
private theorem qcChosenSquare_to_modules {T T' : Scheme.{u}} (f : T' ⟶ T)
    {M N : Q.obj (.mk (op T))} {M' N' M₁ N₁ : Q.obj (.mk (op T'))}
    (a : M ≅ N) (b : (Q.map f.op.toLoc).toFunctor.obj N ≅ N')
    (c : (Q.map f.op.toLoc).toFunctor.obj M ≅ M')
    (k : N' ≅ N₁) (e : M' ≅ M₁) (l : M₁ ≅ N₁)
    (h : ((Q.map f.op.toLoc).toFunctor.mapIso a ≪≫ b) ≪≫ k = c ≪≫ e ≪≫ l) :
    (Scheme.Modules.pullback f).mapIso ((ObjectProperty.ι _).mapIso a) ≪≫
        (ObjectProperty.ι _).mapIso (b ≪≫ k) =
      (ObjectProperty.ι _).mapIso (c ≪≫ e) ≪≫ (ObjectProperty.ι _).mapIso l := by
  have mapped := congrArg ((ObjectProperty.ι _).mapIso) h
  simpa only [CategoryTheory.Functor.mapIso_trans, qcPullbackMapIso_ι, Iso.trans_assoc] using mapped

/-- The original set-sheaf isomorphism and arbitrary scheme pullback
give the same actual generated module comparison in either order. -/
theorem freeFppfSetModuleIso_pullback {T T' : Scheme.{u}}
    (D D' : FppfSetCarrier T) (hD : D.IsLocallySplit) (hD' : D'.IsLocallySplit)
    (e : D ≅ D') (f : T' ⟶ T) :
    (Scheme.Modules.pullback f).mapIso (freeFppfSetModuleIso D D' hD hD' e) ≪≫
        freeFppfSetModulePullbackIso D' hD' f =
      freeFppfSetModulePullbackIso D hD f ≪≫
        freeFppfSetModuleIso ((fppfTopology.overMapPullback (Type u) f).obj D)
          ((fppfTopology.overMapPullback (Type u) f).obj D') (hD.pullback f) (hD'.pullback f)
          ((fppfTopology.overMapPullback (Type u) f).mapIso e) := by
  rw [freeFppfSetModulePullbackIso_eq_descendedIso D hD f,
    freeFppfSetModulePullbackIso_eq_descendedIso D' hD' f]
  have equal := descendedIso_pullback_comparison (D.splitting hD) (D'.splitting hD') e f
    (FppfSetCarrier.splitting ((fppfTopology.overMapPullback (Type u) f).obj D) (hD.pullback f))
    (FppfSetCarrier.splitting ((fppfTopology.overMapPullback (Type u) f).obj D') (hD'.pullback f))
  simpa only [freeFppfSetModuleIso] using qcChosenSquare_to_modules f _ _ _ _ _ _ equal

end SHIGURE.StackQuantities
