import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Formal.SHIGURE.Part2.Families.SchemeRealizations

/-! # Rank partitions and the unranked realization groupoid

Finite locally free carriers pull back on arbitrary schemes. The unranked
pseudofunctor retains the actual primitive structure and coefficient map.
Rank-partition arrows are actual realization isomorphisms on every stratum.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent

noncomputable section
universe u
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig)
variable [Finite sig.SortType]

/-- Finite locally free realizations before fixing a rank vector. -/
abbrev UnrankedRealization (T : Scheme.{u}) :=
  (show ObjectProperty (Discrete (T ⟶ Spec (CommRingCat.of k)) × SchemeTensorStructure T sig)
    from fun E => (∀ s, IsFiniteLocallyFreeModule (E.2.carrier s)) ∧
      SatisfiesSchemeLaws P E.1.as E.2).FullSubcategory

/-- Forget a finite locally free realization to its actual quasi-coherent primitive structure. -/
@[simps]
def unrankedToQuasiCoherent (P : AffineLawPresentation k sig)
    (X : Scheme.{u}) :
    UnrankedRealization P X ⥤ QuasiCoherentSchemeTensorStructure X sig where
  obj A := ⟨A.obj.2, fun s => (A.property.1 s).quasiCoherent⟩
  map m := ObjectProperty.homMk m.hom.2
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- The all-schemes arrow action retains the actual composite base map.
Implementation notes: the product action pulls back the base map and
primitive sheaf data, and the property is preserved by geometric pullback. -/
def unrankedPullback (P : AffineLawPresentation k sig)
    (f : Y ⟶ X) :
    UnrankedRealization P X ⥤ UnrankedRealization P Y where
  obj A := ⟨(Discrete.mk (f ≫ A.obj.1.as),
    (schemeStructurePullback f ((unrankedToQuasiCoherent P X).obj A)).obj),
    ⟨fun s => (A.property.1 s).pullback,
      SatisfiesSchemeLaws.pullback
        (A := (unrankedToQuasiCoherent P X).obj A) A.property.2 f⟩⟩
  map m := ObjectProperty.homMk
    ((schemeBaseMapsPullback f).map m.hom.1,
      (schemeStructurePullbackMap f ((unrankedToQuasiCoherent P X).map m)).hom)
  map_id A := ObjectProperty.hom_ext _ (Prod.ext
    ((schemeBaseMapsPullback f).map_id A.obj.1)
    (SchemeTensorStructure.Hom.ext fun s =>
      (Scheme.Modules.pullback f).map_id (A.obj.2.carrier s)))
  map_comp m n := ObjectProperty.hom_ext _ (Prod.ext
    ((schemeBaseMapsPullback f).map_comp m.hom.1 n.hom.1)
    (SchemeTensorStructure.Hom.ext fun s =>
      (Scheme.Modules.pullback f).map_comp (m.hom.2.onSort s) (n.hom.2.onSort s)))

/-- The all-schemes pullback unit includes the identity base-map equality. -/
def unrankedPullbackId (P : AffineLawPresentation k sig)
    (X : Scheme.{u}) :
    unrankedPullback P (𝟙 X) ≅ 𝟭 (UnrankedRealization P X) := by
  refine NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    (Iso.prod (eqToIso (congrArg Discrete.mk (Category.id_comp A.obj.1.as)))
      ((ObjectProperty.ι (fun B : SchemeTensorStructure X sig =>
          ∀ s, IsQuasiCoherentModule (B.carrier s))).mapIso
        ((schemeStructurePullbackId X).app ((unrankedToQuasiCoherent P X).obj A))))) ?_
  intro A B m
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    exact (Scheme.Modules.pullbackId X).hom.naturality (m.hom.2.onSort s)


/-- Iterated pullback agrees with direct pullback on both the realization
and its actual map to `Spec k`. -/
def unrankedPullbackComp (P : AffineLawPresentation k sig)
    (f : Y ⟶ X) (g : Z ⟶ Y) :
    unrankedPullback P f ⋙ unrankedPullback P g ≅
      unrankedPullback P (g ≫ f) := by
  refine NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    (Iso.prod (eqToIso (congrArg Discrete.mk (Category.assoc g f A.obj.1.as).symm))
      ((ObjectProperty.ι (fun B : SchemeTensorStructure Z sig =>
          ∀ s, IsQuasiCoherentModule (B.carrier s))).mapIso
        ((schemeStructurePullbackComp f g).app ((unrankedToQuasiCoherent P X).obj A))))) ?_
  intro A B m
  apply ObjectProperty.hom_ext
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply SchemeTensorStructure.Hom.ext
    intro s
    exact (Scheme.Modules.pullbackComp g f).hom.naturality (m.hom.2.onSort s)


/-- The pseudofunctor of actual realizations and all structure-preserving
maps over all test schemes, including each object's `k`-structure. -/
def unrankedStructuresPseudofunctor (P : AffineLawPresentation k sig)
    :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (UnrankedRealization P X.unop))
    (fun f => (unrankedPullback P f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (unrankedPullbackId P X.unop))
    (fun f g => Cat.Hom.isoMk (unrankedPullbackComp P f.unop g.unop).symm)
    ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.eqToHom_app]
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply SchemeTensorStructure.Hom.ext
      intro s
      have coherence := congrArg (fun η => η.app (A.obj.2.carrier s))
        (Scheme.Modules.pseudofunctor_associativity h.unop g.unop f.unop)
      simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        Functor.associator_hom_app, eqToHom_app] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.eqToHom_app]
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply SchemeTensorStructure.Hom.ext
      intro s
      have coherence := congrArg (fun η => η.app (A.obj.2.carrier s))
        (Scheme.Modules.pseudofunctor_left_unitality f.unop)
      simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
        eqToHom_app] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.eqToHom_app]
    apply ObjectProperty.hom_ext
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · apply SchemeTensorStructure.Hom.ext
      intro s
      have coherence := congrArg (fun η => η.app (A.obj.2.carrier s))
        (Scheme.Modules.pseudofunctor_right_unitality f.unop)
      simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
        eqToHom_app] using coherence

/-- The all-scheme groupoid with finite locally free carriers and no
fixed rank vector; its fiber retains every structural base map. -/
def unrankedRealizationPseudofunctor (P : AffineLawPresentation k sig) : SchemePF.{u} :=
  corePseudofunctor (unrankedStructuresPseudofunctor P)

/-- The unranked stack fiber is the actual maximal realization groupoid. -/
def unrankedRealizationFiber (T : Scheme.{u}) :
    Fiber (unrankedRealizationPseudofunctor P) T ≌ Core (UnrankedRealization P T) :=
  CategoryTheory.Equivalence.refl

/-- Objects of the stack coproduct are locally assigned rank vectors.
Open-and-closed rank strata permit a disconnected test scheme to have
different ranks on different components, as required by 6.4. -/
structure RankDecompositionData (T : Scheme.{u}) where
  base : T ⟶ Spec (CommRingCat.of k)
  opens : (sig.SortType → ℕ) → T.Opens
  closed (n : sig.SortType → ℕ) : IsClosed (opens n : Set T)
  disjoint : Pairwise fun n m => Disjoint (opens n) (opens m)
  cover : (⨆ n, opens n) = ⊤
  piece (n : sig.SortType → ℕ) : SchemeRealization P n ((opens n).ι ≫ base)

/-- Equality transport of the base and open partition changes only the
expression of a rank piece, preserving the original realization category. -/
def transportRankPiece {T : Scheme.{u}} (A B : RankDecompositionData P T)
    (hb : A.base = B.base) (hU : A.opens = B.opens) (n : sig.SortType → ℕ) :
    SchemeRealization P n ((A.opens n).ι ≫ A.base) := by
  let E : SchemeRealization P n ((B.opens n).ι ≫ A.base) := hb.symm ▸ B.piece n
  exact hU.symm ▸ E

/-- Morphisms in the rank coproduct preserve strata and are actual
structure isomorphisms on every corresponding open piece. -/
structure RankDecompositionData.Hom {T : Scheme.{u}} (A B : RankDecompositionData P T) where
  base_eq : A.base = B.base
  opens_eq : A.opens = B.opens
  piece (n : sig.SortType → ℕ) : A.piece n ≅ transportRankPiece P A B base_eq opens_eq n

omit [Finite sig.SortType] in
/-- Rank-decomposition morphisms are determined by their actual isomorphisms on every stratum. -/
@[ext] theorem RankDecompositionData.Hom.ext {T : Scheme.{u}} {A B : RankDecompositionData P T}
    (f g : RankDecompositionData.Hom P A B) (h : ∀ n, f.piece n = g.piece n) : f = g := by
  rcases f with ⟨fb, fo, fp⟩
  rcases g with ⟨gb, go, gp⟩
  have hp : fp = gp := funext h
  subst gp
  rfl

/-- The identity isomorphism on every piece defines the identity rank-data arrow. -/
private def rankDecompositionId {T : Scheme.{u}} (A : RankDecompositionData P T) :
    RankDecompositionData.Hom P A A := ⟨rfl, rfl, fun _ => Iso.refl _⟩

/-- Compose rank-data arrows on their corresponding open pieces. -/
private def rankDecompositionComp {T : Scheme.{u}} {A B C : RankDecompositionData P T}
    (f : RankDecompositionData.Hom P A B) (g : RankDecompositionData.Hom P B C) :
    RankDecompositionData.Hom P A C := by
  rcases A with ⟨ab, ao, ac, ad, av, ap⟩
  rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
  rcases C with ⟨cb, co, cc, cd, cv, cp⟩
  rcases f with ⟨fb, fo, fp⟩
  rcases g with ⟨gb, go, gp⟩
  dsimp at fb fo gb go
  subst bb
  subst bo
  subst cb
  subst co
  exact ⟨rfl, rfl, fun n => fp n ≪≫ gp n⟩

/-- Invert a rank-data arrow on each corresponding open piece. -/
private def rankDecompositionInv {T : Scheme.{u}} {A B : RankDecompositionData P T}
    (f : RankDecompositionData.Hom P A B) : RankDecompositionData.Hom P B A := by
  rcases A with ⟨ab, ao, ac, ad, av, ap⟩
  rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
  rcases f with ⟨fb, fo, fp⟩
  dsimp at fb fo
  subst bb
  subst bo
  exact ⟨rfl, rfl, fun n => (fp n).symm⟩

/-- The coproduct's arrows compose the rank-piece structure isomorphisms. -/
instance RankDecompositionData.category (T : Scheme.{u}) :
    Category.{u} (RankDecompositionData P T) where
  Hom := RankDecompositionData.Hom P
  id := rankDecompositionId P
  comp := rankDecompositionComp P
  id_comp {A B} f := by
    rcases A with ⟨ab, ao, ac, ad, av, ap⟩
    rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
    rcases f with ⟨fb, fo, fp⟩
    dsimp at fb fo
    subst bb
    subst bo
    apply RankDecompositionData.Hom.ext
    intro n
    apply Iso.ext
    exact Category.id_comp _
  comp_id {A B} f := by
    rcases A with ⟨ab, ao, ac, ad, av, ap⟩
    rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
    rcases f with ⟨fb, fo, fp⟩
    dsimp at fb fo
    subst bb
    subst bo
    apply RankDecompositionData.Hom.ext
    intro n
    apply Iso.ext
    exact Category.comp_id _
  assoc {A B C D} f g h := by
    rcases A with ⟨ab, ao, ac, ad, av, ap⟩
    rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
    rcases C with ⟨cb, co, cc, cd, cv, cp⟩
    rcases D with ⟨db, do_, dc, dd, dv, dp⟩
    rcases f with ⟨fb, fo, fp⟩
    rcases g with ⟨gb, go, gp⟩
    rcases h with ⟨hb, ho, hp⟩
    dsimp at fb fo gb go hb ho
    subst bb
    subst bo
    subst cb
    subst co
    subst db
    subst do_
    apply RankDecompositionData.Hom.ext
    intro n
    apply Iso.ext
    exact Category.assoc _ _ _

/-- The rank coproduct retains all isomorphisms on all rank pieces. -/
instance RankDecompositionData.isGroupoid (T : Scheme.{u}) :
    IsGroupoid (RankDecompositionData P T) := by
  refine ⟨fun {A B} f => ?_⟩
  refine ⟨⟨rankDecompositionInv P f, ?_, ?_⟩⟩
  · rcases A with ⟨ab, ao, ac, ad, av, ap⟩
    rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
    rcases f with ⟨fb, fo, fp⟩
    dsimp at fb fo
    subst bb
    subst bo
    apply RankDecompositionData.Hom.ext
    intro n
    apply Iso.ext
    exact (fp n).hom_inv_id
  · rcases A with ⟨ab, ao, ac, ad, av, ap⟩
    rcases B with ⟨bb, bo, bc, bd, bv, bp⟩
    rcases f with ⟨fb, fo, fp⟩
    dsimp at fb fo
    subst bb
    subst bo
    apply RankDecompositionData.Hom.ext
    intro n
    apply Iso.ext
    exact (fp n).inv_hom_id

end
end SHIGURE.RealizationFamilies.Quotient
