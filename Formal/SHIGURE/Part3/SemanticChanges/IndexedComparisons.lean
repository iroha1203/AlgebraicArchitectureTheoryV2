import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPresentation

/-!
# Theory-indexed comparisons and total semantic changes

The second step of Theorem 7.6 retains the interpretation index and
recovers comparisons that also change the endpoint theories. The first
step, evaluation of the primitive comparison presentation, is the
`mixedReadout`/`sharedMixedReadout` equivalence; this file assembles its
semantic target over all interpretation indices.

## Implementation notes

Derivation trees are absent from the objects. The interpretation is an
arrow of the already chosen theory category, and comparison arrows are
the actual isomorphisms in the total category. Their two component
conditions expose the theory square and the state square with `κ`.
-/

open CategoryTheory

universe u v w z

namespace SHIGURE.SemanticChanges

variable {J : Type u} [Category.{v} J] (F : TheorySemantics J)

/-- The interpretation-indexed semantic target of the primitive readout in
Theorem 7.6, before assembling a total arrow. -/
structure IndexedChange where
  /-- The source theory and its independent realization. -/
  source : TotalCategory F
  /-- The target theory and its independent realization. -/
  target : TotalCategory F
  /-- The retained interpretation index; no derivation tree is added. -/
  interpretation : source.base ⟶ target.base
  /-- The semantic arrow recovered from the primitive comparison equations. -/
  state : source.fiber ⟶ (F.map interpretation.op.toLoc).toFunctor.obj target.fiber

/-- Assemble the actual total semantic arrow from its index and state component. -/
def indexedArrow (x : IndexedChange F) : Arrow (TotalCategory F) :=
  Arrow.mk (Pseudofunctor.CoGrothendieck.Hom.mk x.interpretation x.state)

/-- All comparisons, including endpoint theory isomorphisms. -/
abbrev IndexedComparisonGroupoid := InducedCategory (ChangeGroupoid (TotalCategory F))
  (fun x : IndexedChange F => (⟨indexedArrow F x⟩ : ChangeGroupoid (TotalCategory F)))

/-- Theorem 7.6's assembly functor uses the actual total-category square. -/
def indexedReadout : IndexedComparisonGroupoid F ⥤ ChangeGroupoid (TotalCategory F) :=
  inducedFunctor _

/-- Recover the index and state component of an arbitrary total semantic arrow. -/
def indexedOfArrow (x : Arrow (TotalCategory F)) : IndexedChange F :=
  ⟨x.left, x.right, x.hom.base, x.hom.fiber⟩

/-- Assembly and decomposition recover every total semantic arrow. -/
theorem indexedArrow_indexedOfArrow (x : Arrow (TotalCategory F)) :
    indexedArrow F (indexedOfArrow F x) = x := by
  cases x
  rfl

/-- Theorem 7.6: interpretation indices and endpoint theory comparisons
recover the whole change groupoid of the total category. -/
theorem indexedReadout_isEquivalence : (indexedReadout F).IsEquivalence := by
  let R := indexedReadout F
  refine { faithful := (fullyFaithfulInducedFunctor _).faithful,
           full := (fullyFaithfulInducedFunctor _).full, essSurj := R.essSurj_of_surj ?_ }
  rintro ⟨x⟩
  exact ⟨indexedOfArrow F x, congrArg Core.mk (indexedArrow_indexedOfArrow F x)⟩

/-- The comparison with the entire total change groupoid, with its specified
assembly functor rather than an unrelated categorical equivalence. -/
noncomputable def indexedComparisonEquivalence :
    IndexedComparisonGroupoid F ≌ ChangeGroupoid (TotalCategory F) :=
  letI := indexedReadout_isEquivalence F
  (indexedReadout F).asEquivalence

/-- The theory isomorphism carried by an endpoint comparison. -/
def totalIsoTheory {A B : TotalCategory F} (a : A ≅ B) : A.base ≅ B.base :=
  (Pseudofunctor.CoGrothendieck.forget F).mapIso a

/-- An invertible total endpoint comparison has an invertible state
component into the pullback along its theory isomorphism. -/
theorem totalIso_state_isIso {A B : TotalCategory F} (a : A ≅ B) : IsIso a.hom.fiber := by
  let p := Pseudofunctor.CoGrothendieck.forget F
  let c := Pseudofunctor.CoGrothendieck.cartesianLift B.fiber a.hom.base
  letI : IsIso a.hom.base := (totalIsoTheory F a).isIso_hom
  letI : Functor.IsStronglyCartesian p a.hom.base c :=
    Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift B.fiber a.hom.base
  letI : IsIso c := Functor.IsStronglyCartesian.isIso_of_base_isIso p a.hom.base c
  let i := HasFibers.ι (p := p) A.base
  have factor : i.map a.hom.fiber ≫ c = a.hom := by
    change (Pseudofunctor.CoGrothendieck.ι F A.base).map a.hom.fiber ≫ c = a.hom
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _
      (by simp [Pseudofunctor.CoGrothendieck.ι, c])
    simp [c, Pseudofunctor.CoGrothendieck.ι,
      F.mapComp_id_right_inv_app, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom,
      ← Cat.Hom₂.comp_app]
  haveI : IsIso (i.map a.hom.fiber ≫ c) := by
    rw [factor]
    infer_instance
  haveI : IsIso (i.map a.hom.fiber) := IsIso.of_isIso_comp_right _ c
  letI : p.IsHomLift (𝟙 A.base) (asIso (i.map a.hom.fiber)).hom :=
    HasFibers.homLift (p := p) a.hom.fiber
  let e := HasFibers.Fib.isoMk (p := p) (asIso (i.map a.hom.fiber)) (by infer_instance)
  have same : e.hom = a.hom.fiber := by
    apply i.map_injective
    exact HasFibers.Fib.map_homMk _
  exact same ▸ e.isIso_hom

/-- Theorem 7.6: a comparison is exactly a pair of endpoint isomorphisms
satisfying the commuting semantic square. -/
def indexedComparisonHomEquiv (x y : IndexedComparisonGroupoid F) :
    (x ⟶ y) ≃
      {p : (x.source ≅ y.source) × (x.target ≅ y.target) //
        (indexedArrow F x).hom ≫ p.2.hom = p.1.hom ≫ (indexedArrow F y).hom} where
  toFun f := ⟨⟨(Arrow.leftFunc.mapIso f.hom.iso), (Arrow.rightFunc.mapIso f.hom.iso)⟩, f.hom.iso.hom.w.symm⟩
  invFun p := InducedCategory.homMk ⟨Arrow.isoMk p.val.1 p.val.2 p.property.symm⟩
  left_inv _ := by
    apply InducedCategory.hom_ext
    apply Core.hom_ext
    apply Arrow.hom_ext <;> rfl
  right_inv _ := by
    apply Subtype.ext
    apply Prod.ext <;> apply Iso.ext <;> rfl

/-- The two component equations of Theorem 7.6. The first is `βu = u'α`;
the second contains the actual total compositions, whose state formula is
`totalState_comp`, including each `κ` component. -/
theorem totalSquare_iff {A B A' B' : TotalCategory F}
    (f : A ⟶ B) (f' : A' ⟶ B') (a : A ≅ A') (b : B ≅ B') :
    f ≫ b.hom = a.hom ≫ f' ↔
      ∃ same : f.base ≫ b.hom.base = a.hom.base ≫ f'.base,
        (f ≫ b.hom).fiber = (a.hom ≫ f').fiber ≫
          eqToHom (congrArg
            (fun q : A.base ⟶ B'.base => (F.map q.op.toLoc).toFunctor.obj B'.fiber) same.symm) := by
  constructor
  · intro h
    refine ⟨congrArg Pseudofunctor.CoGrothendieck.Hom.base h, ?_⟩
    exact Pseudofunctor.CoGrothendieck.Hom.congr h
  · rintro ⟨same, state⟩
    exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ same state

end SHIGURE.SemanticChanges
