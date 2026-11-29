import Formal.SHIGURE.Part2.Quotient.TorsorDescent
import Formal.SHIGURE.Part2.Quotient.RealizationFrameTransformation
import Formal.SHIGURE.Part2.Quotient.RealizationFrameFull
import Formal.SHIGURE.Part2.Quotient.RegularQuotientCharts
import Formal.SHIGURE.Part2.Schemes.FullyFaithfulLocalLifting
import Formal.SHIGURE.Part2.Schemes.PseudofunctorEquivalenceOfFibers

/-! # The natural realization-quotient equivalence

The original frame functor is fully faithful. Actual local universal free
models descend through the realization comparison, and quotient morphism
descent recovers the global comparison. These proved fiber equivalences
promote the original frame transformation to a natural equivalence.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite StackGeometry SchemeDescent
open scoped MonoidalCategory Pseudofunctor.StrongTrans CategoryTheory.MonObj

noncomputable section
universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- The discrete coefficient-map category has unique parallel arrows after lifting. -/
private theorem coefficientBase_hom_ext {T : Scheme.{u}}
    {a b : Fiber (representedScheme (Spec (CommRingCat.of k))) T} (f g : a ⟶ b) : f = g :=
  @Subsingleton.elim (a.down ⟶ b.down) inferInstance f g

/-- Reading the structural base map is functorial on actual realization isomorphisms. -/
private def realizationBaseFunctor (T : Scheme.{u}) :
    Fiber (schemeRealizationCorePseudofunctor P rank) T ⥤
      Fiber (representedScheme (Spec (CommRingCat.of k))) T where
  obj E := ⟨E.of.obj.1⟩
  map f := f.iso.hom.hom.1
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- The actual coefficient-base map is retained by the realization stack
on all Scheme, rather than changing its indexing category to affines. -/
def realizationBase : (schemeRealizationCorePseudofunctor P rank).StrongTrans
    (representedScheme (Spec (CommRingCat.of k))) where
  app a := (realizationBaseFunctor P rank (unop a.as)).toCatHom
  naturality g := Cat.Hom.isoMk (NatIso.ofComponents (fun E => eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    change g.as.unop ≫ E.of.obj.1.as = g.as.unop ≫ E.of.obj.1.as
    rfl)) (by
    intros
    exact coefficientBase_hom_ext _ _))
  naturality_naturality := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext E
    exact coefficientBase_hom_ext _ _
  naturality_id := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext E
    exact coefficientBase_hom_ext _ _
  naturality_comp := by
    intros
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext E
    exact coefficientBase_hom_ext _ _

/-- The universal based realization defines the atlas map into Real_n. -/
def basedAtlas : (representedScheme (basedScheme P rank)).StrongTrans
    (schemeRealizationCorePseudofunctor P rank) :=
  schemePoint _ ⟨⟨(⟨basedSchemeBase P rank⟩, (basedUniversal P rank).obj),
    (basedUniversal P rank).property⟩⟩

/-- Forgetting a surjective marking gives the exact map in Theorem 6.7.
Its source is the AC-10 representing scheme for all marked realizations. -/
def markingForget (generators : sig.SortType → ℕ) :
    (representedScheme (Marked.markedScheme P generators rank)).StrongTrans
      (schemeRealizationCorePseudofunctor P rank) :=
  let E := (Marked.universalMarked P generators rank).obj.realization
  schemePoint _ ⟨⟨(⟨Marked.markedSchemeBase P generators rank⟩, E.obj), E.property⟩⟩

/-- Genuine local free models descend through the original fppf comparison. -/
private theorem exists_realizationFrame_preimage (T : Scheme.{u})
    (Q : QuotientObject (basedAction P rank) T) :
    ∃ E : Core (allSchemeRealizations P rank T),
      Nonempty ((realizationFrameFunctor P rank T).obj E ≅ Q) := by
  obtain ⟨cover, hlocal⟩ := realizationFrameFunctor_localPreimages P rank T Q
  choose M hM using hlocal
  letI := fppfRealizationCoreComparison_isEquivalence P rank cover
  have hFF : ∀ Y : Scheme.{u},
      ((realizationToQuotient P rank).app (.mk (op Y))).toFunctor.FullyFaithful := by
    intro Y
    rw [realizationToQuotient_app]
    exact Functor.FullyFaithful.ofFullyFaithful (realizationFrameFunctor P rank Y)
  have e (i) :
      ((realizationToQuotient P rank).app (.mk (op (cover.X i)))).toFunctor.obj (M i) ≅
        ((quotientPseudofunctor (basedAction P rank)).map
          ((cover.f i).op.toLoc)).toFunctor.obj Q := by
    rw [realizationToQuotient_app]
    exact Classical.choice (hM i)
  obtain ⟨E, hE⟩ := FullyFaithfulLocalLifting.exists_lift
    (realizationToQuotient P rank) hFF cover.f
    (quotientFppfComparison_fullyFaithful (basedAction P rank) cover) Q M e
  refine ⟨E, ?_⟩
  simpa only [realizationToQuotient_app] using hE

private instance realizationFrameFunctor_essSurj (T : Scheme.{u}) :
    (realizationFrameFunctor P rank T).EssSurj where
  mem_essImage Q := exists_realizationFrame_preimage P rank T Q

/-- The inverse object is chosen from the actual descended local free models. -/
private def realizationFrameEquivalence (T : Scheme.{u}) :
    Core (allSchemeRealizations P rank T) ≌ QuotientObject (basedAction P rank) T := by
  letI : (realizationFrameFunctor P rank T).IsEquivalence := {}
  exact (realizationFrameFunctor P rank T).asEquivalence

/-- The original frame strong transformation, promoted by its proved fiber equivalences. -/
private def realizationQuotientEquivalenceCore : Bicategory.Equivalence
    (schemeRealizationCorePseudofunctor P rank)
    (quotientPseudofunctor (basedAction P rank)) :=
  PseudofunctorEquivalenceOfFibers.equivalence (realizationToQuotient P rank)
    (fun a => realizationFrameEquivalence P rank a.as.unop)
    (fun a => eqToIso (realizationToQuotient_app P rank a))

/-- The inverse functor descends free realizations along a torsor's fppf
trivializations using the actual realization descent of Lemma 6.2. -/
def quotientToRealization : (quotientPseudofunctor (basedAction P rank)).StrongTrans
    (schemeRealizationCorePseudofunctor P rank) := (realizationQuotientEquivalenceCore P rank).inv

/-- Theorem 6.7: the natural groupoid quotient equivalence includes all
test schemes, all structure isomorphisms, and its pullback coherence. -/
def realizationQuotientEquivalence : Bicategory.Equivalence
    (schemeRealizationCorePseudofunctor P rank)
    (quotientPseudofunctor (basedAction P rank)) := realizationQuotientEquivalenceCore P rank

/-- The natural equivalence uses the explicitly constructed frame functor. -/
def realizationQuotientEquivalence_forward : TransIso
    (realizationQuotientEquivalence P rank).hom (realizationToQuotient P rank) := Iso.refl _

/-- The inverse of the natural equivalence uses actual coefficient descent. -/
def realizationQuotientEquivalence_backward : TransIso
    (realizationQuotientEquivalence P rank).inv (quotientToRealization P rank) := Iso.refl _

/-- The actual frame functor reads exactly the original coefficient map. -/
private theorem realizationFrameFunctor_base (T : Scheme.{u})
    (E : Core (allSchemeRealizations P rank T)) :
    ((realizationFrameFunctor P rank T).obj E).base = E.of.obj.1.as := by
  rcases E with ⟨⟨⟨⟨b⟩, A⟩, hA⟩⟩
  let E0 : SchemeRealization P rank b := ⟨A, hA⟩
  change ((realizationFrameFunctor P rank T).obj (realizationCoreObject P rank E0)).base = b
  rw [realizationFrameFunctor_obj_core, quotientObjectOfRealization_base]

/-- The coefficient comparison is natural on all schemes and every actual arrow. -/
private def realizationToQuotient_overBase : TransIso
    (Pseudofunctor.StrongTrans.vcomp (realizationToQuotient P rank)
      (quotientBase (basedAction P rank))) (realizationBase P rank) := by
  apply Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun E => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      change ((realizationFrameFunctor P rank a.as.unop).obj E).base = E.of.obj.1.as
      exact realizationFrameFunctor_base P rank a.as.unop E)) (by
        intros
        exact coefficientBase_hom_ext _ _))) ?_
  intros
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext E
  exact coefficientBase_hom_ext _ _

/-- The quotient equivalence preserves each object's actual map to
Spec k, so it is a quotient presentation over the fixed coefficient ring. -/
def realizationQuotientEquivalence_overBase : TransIso
    (Pseudofunctor.StrongTrans.vcomp (realizationQuotientEquivalence P rank).hom
      (quotientBase (basedAction P rank))) (realizationBase P rank) := realizationToQuotient_overBase P rank

/-- Reading the base of the actual pullback family is postcomposition by its structure map. -/
private def realizationPoint_overBase {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (E : SchemeRealization P rank b) : TransIso
    (Pseudofunctor.StrongTrans.vcomp
      (schemePoint _ (realizationFiberObject P rank E)) (realizationBase P rank))
    (representedSchemeMap b) := by
  apply Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun f => eqToIso (by
      apply ULift.ext
      apply Discrete.ext
      rfl)) (by
        intros
        exact coefficientBase_hom_ext _ _))) ?_
  intros
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext f
  exact coefficientBase_hom_ext _ _

/-- The based atlas is a map over the actual coefficient base. -/
def basedAtlas_overBase : TransIso
    (Pseudofunctor.StrongTrans.vcomp (basedAtlas P rank) (realizationBase P rank))
    (representedSchemeMap (basedSchemeBase P rank)) :=
  realizationPoint_overBase P rank (basedUniversal P rank)

/-- The marking-forgetful map retains the representing scheme's base map. -/
def markingForget_overBase (generators : sig.SortType → ℕ) : TransIso
    (Pseudofunctor.StrongTrans.vcomp (markingForget P rank generators) (realizationBase P rank))
    (representedSchemeMap (Marked.markedSchemeBase P generators rank)) :=
  realizationPoint_overBase P rank (Marked.universalMarked P generators rank).obj.realization

end

end SHIGURE.RealizationFamilies.Quotient
