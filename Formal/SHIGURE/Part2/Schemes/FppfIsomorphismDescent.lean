import Formal.SHIGURE.Part2.Schemes.FppfSubcanonical

/-!
# Descent of isomorphisms along an fppf cover

A morphism whose actual base changes to every member of the original fppf
cover are isomorphisms is itself an isomorphism. The inverse is constructed
by descending the compatible local inverses as actual scheme morphisms.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

/-- A monomorphic pullback projection detects equality of lifts with the
same map to the base-change scheme. -/
private theorem eq_of_lifts_of_mono_pullback_snd {X Y U T : Scheme.{u}}
    (f : Y ⟶ X) (c : U ⟶ X) [Mono (pullback.snd f c)]
    (a b : T ⟶ Y) (r : T ⟶ U)
    (ha : a ≫ f = r ≫ c) (hb : b ≫ f = r ≫ c) : a = b := by
  have equal : pullback.lift a r ha = pullback.lift b r hb := by
    apply (cancel_mono (pullback.snd f c)).1
    simp only [pullback.lift_snd]
  have first := congrArg (fun g => g ≫ pullback.fst f c) equal
  simpa only [pullback.lift_fst] using first

/-- Monomorphisms descend from the actual pullback projections on an
arbitrary original fppf covering family. -/
theorem mono_of_fppfCover_pullback_snd {X Y : Scheme.{u}} (f : Y ⟶ X)
    (cover : FppfCover.{u,v} X)
    (h : ∀ i, Mono (pullback.snd f (cover.f i))) : Mono f where
  right_cancellation := by
    intro T a b equal
    let W := cover.pullback₁ (a ≫ f)
    apply fppfCover_hom_ext W
    intro i
    let r := W.f i
    let s := cover.pullbackHom (a ≫ f) i
    have triangle : s ≫ cover.f i = r ≫ a ≫ f := cover.pullbackHom_map (a ≫ f) i
    have ha : (r ≫ a) ≫ f = s ≫ cover.f i := by
      rw [Category.assoc, ← triangle]
    have hb : (r ≫ b) ≫ f = s ≫ cover.f i := by
      rw [Category.assoc, ← equal, ← triangle]
    letI := h i
    exact eq_of_lifts_of_mono_pullback_snd f (cover.f i) (r ≫ a) (r ≫ b) s ha hb

/-- A morphism is an isomorphism if its actual base changes to all members
of an arbitrary fppf cover are isomorphisms. No inverse or descent
certificate is supplied: compatible local inverses descend as scheme maps. -/
theorem isIso_of_fppfCover_pullback_snd {X Y : Scheme.{u}} (f : Y ⟶ X)
    (cover : FppfCover.{u,v} X)
    (h : ∀ i, IsIso (pullback.snd f (cover.f i))) : IsIso f := by
  haveI : Mono f := mono_of_fppfCover_pullback_snd f cover (fun i => by
    letI := h i
    infer_instance)
  let localInverse (i : cover.I₀) : cover.X i ⟶ Y :=
    @inv _ _ _ _ (pullback.snd f (cover.f i)) (h i) ≫ pullback.fst f (cover.f i)
  have over (i : cover.I₀) : localInverse i ≫ f = cover.f i := by
    letI := h i
    dsimp only [localInverse]
    rw [Category.assoc, pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have compatible : Presieve.Arrows.Compatible (yoneda.obj Y) cover.f localInverse := by
    intro i j T a b w
    change a ≫ localInverse i = b ≫ localInverse j
    apply (cancel_mono f).1
    simpa only [Category.assoc, over] using w
  obtain ⟨g, hg, _⟩ := fppfSchemeMaps_existUnique cover localInverse compatible
  have gf : g ≫ f = 𝟙 X := by
    apply fppfCover_hom_ext cover
    intro i
    rw [← Category.assoc, hg, over, Category.comp_id]
  have fg : f ≫ g = 𝟙 Y := by
    apply (cancel_mono f).1
    rw [Category.assoc, gf, Category.comp_id, Category.id_comp]
  exact ⟨⟨g, fg, gf⟩⟩

/-- The actual base change of a slice morphism is its ordinary base change
along the pulled-back covering map, up to the canonical nested-pullback
isomorphism. -/
private theorem isIso_pullback_snd_of_overPullback
    {C : Type*} [Category C] [HasPullbacks C] {X S T U : C}
    (a : S ⟶ X) (b : T ⟶ X) (f : S ⟶ T) (w : f ≫ b = a) (c : U ⟶ X)
    (h : IsIso (((Over.pullback c).map (Over.homMk f w : Over.mk a ⟶ Over.mk b)).left)) :
    IsIso (pullback.snd f (pullback.fst b c)) := by
  subst a
  let e := pullbackRightPullbackFstIso b c f
  have comparison : e.hom ≫ ((Over.pullback c).map (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b)).left =
      pullback.snd f (pullback.fst b c) := by
    change e.hom ≫ pullback.lift (pullback.fst (f ≫ b) c ≫ f) (pullback.snd (f ≫ b) c)
      (by rw [Category.assoc, pullback.condition]) = pullback.snd f (pullback.fst b c)
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      change (pullbackRightPullbackFstIso b c f).hom ≫ pullback.fst (f ≫ b) c ≫ f = _
      rw [pullbackRightPullbackFstIso_hom_fst_assoc]
      exact pullback.condition
    · simp only [Category.assoc, pullback.lift_snd]
      exact pullbackRightPullbackFstIso_hom_snd b c f
  rw [← comparison]
  letI := h
  infer_instance

/-- An actual morphism over a scheme is an isomorphism when its slice
pullbacks to every member of the original fppf cover are isomorphisms.
The original cover-index universe is retained. -/
theorem isIso_of_fppfCover_overPullback {X S T : Scheme.{u}}
    (a : S ⟶ X) (b : T ⟶ X) (f : S ⟶ T) (w : f ≫ b = a)
    (cover : FppfCover.{u,v} X)
    (h : ∀ i, IsIso (((Over.pullback (cover.f i)).map (Over.homMk f w : Over.mk a ⟶ Over.mk b)).left)) : IsIso f := by
  apply isIso_of_fppfCover_pullback_snd f (cover.pullback₁ b)
  intro i
  exact isIso_pullback_snd_of_overPullback a b f w (cover.f i) (h i)

end

end SHIGURE.SchemeDescent
