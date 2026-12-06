import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFramedMode

/-! # Whole mode comparisons and coefficient transport

The original bounded endpoint, full comparison and coefficient consumers
use the already constructed framed mode and its original state-square iff.
All inverse endpoint data and all changing-theory comparison fibers are retained.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section WholeModeComparisons

open SHIGURE.SemanticChanges

variable {X : Scheme.{u}} {S T S' T' : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
  [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds T.signature}
  {d' : SheafPolynomialDegreeBounds S'.signature} {e' : SheafPolynomialDegreeBounds T'.signature}

variable {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X T n e}
  {A' : SheafPolynomialModel X S' m' d'} {B' : SheafPolynomialModel X T' n' e'}
  {a : Interpretation S S'} {b : Interpretation T T'}
  {i : Interpretation S T} {j : Interpretation S' T'}
  (α : S ≅ S') (β : T ≅ T')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)

/-- General α/β/q/κ comparisons become actual total-mode comparisons through
their independently supplied endpoints and their original raw square. -/
def SheafPolynomialChangeComparison.toModeComparison
    (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    TotalComparison ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (boundedModeChange i A B H) (boundedModeChange j A' B' K) :=
  ⟨boundedModeComparisonData α β ha hb c.val, ObjectProperty.hom_ext _ q,
    (boundedModeComparison_stateSquare_iff α β ha hb H K q c.val).2 c.rawSquare⟩

/-- The original comparison supplies a whole actual arrow iso, including its
inverse, in the same generic change category used by the other modes. -/
def SheafPolynomialChangeComparison.toModeArrowIso
    (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    Arrow.mk (boundedModeChange i A B H) ≅ Arrow.mk (boundedModeChange j A' B' K) :=
  (c.toModeComparison α β ha hb H K q).toArrowIso


/-- Every state comparison in the original α-fiber comes from one whole
original sheaf endpoint. The inverse direction is generated from its state
iso; it is not an additional input condition. -/
theorem boundedModeEndpoint_surjective (a : Interpretation S S') (α : S ≅ S')
    (ha : Theory.ofInterpretation a = α.hom)
    (A : SheafPolynomialModel X S m d) (A' : SheafPolynomialModel X S' m' d')
    (e : TotalEndpointIso
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (boundedModeObject A) (boundedModeObject A'))
    (theory : e.theoryIso = ObjectProperty.isoMk _ α) :
    ∃ c : SheafPolynomialEndpointIso a A A', boundedModeEndpoint a α ha A A' c = e := by
  rcases e with ⟨γ, state⟩
  change γ = ObjectProperty.isoMk _ α at theory
  subst γ
  let c := (boundedModeEndpointStateEquiv a α ha A A').symm state
  refine ⟨c, ?_⟩
  change TotalEndpointIso.mk
      (F := (LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (X := boundedModeObject A) (Y := boundedModeObject A') (ObjectProperty.isoMk _ α)
      ((boundedModeEndpointStateEquiv a α ha A A') c) =
    TotalEndpointIso.mk
      (F := (LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (X := boundedModeObject A) (Y := boundedModeObject A') (ObjectProperty.isoMk _ α) state
  rw [Equiv.apply_symm_apply]

/-- Retaining the original theory iso, whole mode endpoint recovery is
injective on the original sheaf data, including the inverse family. -/
theorem boundedModeEndpoint_injective (a : Interpretation S S') (α : S ≅ S')
    (ha : Theory.ofInterpretation a = α.hom)
    (A : SheafPolynomialModel X S m d) (A' : SheafPolynomialModel X S' m' d') :
    Function.Injective (boundedModeEndpoint a α ha A A') := by
  intro c e same
  apply (boundedModeEndpointStateEquiv a α ha A A').injective
  have states : HEq (boundedModeEndpoint a α ha A A' c).stateIso
      (boundedModeEndpoint a α ha A A' e).stateIso := by rw [same]
  exact eq_of_heq states

/-- For the original α/β/q, every actual whole comparison with those theory
endpoints is recovered from the original sheaf comparison and conversely.
The unrestricted state square retains the actual two κ transports. -/
def boundedModeComparisonEquiv :
    SheafPolynomialChangeComparison α β ha hb H K q ≃
      {e : TotalComparison
        ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
        (boundedModeChange i A B H) (boundedModeChange j A' B' K) //
        e.val.source.theoryIso = ObjectProperty.isoMk _ α ∧
          e.val.target.theoryIso = ObjectProperty.isoMk _ β} where
  toFun c := ⟨c.toModeComparison α β ha hb H K q, rfl, rfl⟩
  invFun e := by
    let c₀ := (boundedModeEndpoint_surjective a α ha A A'
      e.val.val.source e.property.1).choose
    have h₀ := (boundedModeEndpoint_surjective a α ha A A'
      e.val.val.source e.property.1).choose_spec
    let c₁ := (boundedModeEndpoint_surjective b β hb B B'
      e.val.val.target e.property.2).choose
    have h₁ := (boundedModeEndpoint_surjective b β hb B B'
      e.val.val.target e.property.2).choose_spec
    let c := (c₀, c₁)
    have whole : boundedModeComparisonData α β ha hb c = e.val.val :=
      TotalComparisonData.ext h₀ h₁
    have certified : (boundedModeComparisonData α β ha hb c).Square
        (boundedModeChange i A B H) (boundedModeChange j A' B' K) := by
      rw [whole]
      exact e.val.property
    have state : (boundedModeComparisonData α β ha hb c).StateSquare
        (boundedModeChange i A B H) (boundedModeChange j A' B' K)
        (ObjectProperty.hom_ext _ q) := certified.choose_spec
    exact SheafPolynomialChangeComparison.ofRawSquare c
      ((boundedModeComparison_stateSquare_iff α β ha hb H K q c).1 state)
  left_inv c := by
    apply SheafPolynomialChangeComparison.ext
    apply Prod.ext
    · apply boundedModeEndpoint_injective a α ha A A'
      exact (boundedModeEndpoint_surjective a α ha A A'
        (c.toModeComparison α β ha hb H K q).val.source rfl).choose_spec
    · apply boundedModeEndpoint_injective b β hb B B'
      exact (boundedModeEndpoint_surjective b β hb B B'
        (c.toModeComparison α β ha hb H K q).val.target rfl).choose_spec
  right_inv e := by
    apply Subtype.ext
    apply TotalComparison.ext
    apply TotalComparisonData.ext
    · exact (boundedModeEndpoint_surjective a α ha A A' e.val.val.source e.property.1).choose_spec
    · exact (boundedModeEndpoint_surjective b β hb B B' e.val.val.target e.property.2).choose_spec


/-- Every actual total-mode comparison is recovered, without fixing either
theory iso or a representative in advance. Quotient representatives are
chosen inside the proof; the output whole comparison is the original one. -/
theorem boundedModeComparison_all
    (e : TotalComparison
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')
      (boundedModeChange i A B H) (boundedModeChange j A' B' K)) :
    ∃ (α : S ≅ S') (β : T ≅ T') (a : Interpretation S S') (b : Interpretation T T')
      (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
      (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j),
      ∃ c : SheafPolynomialChangeComparison α β ha hb H K q,
        c.toModeComparison α β ha hb H K q = e := by
  let α : S ≅ S' := {
    hom := e.val.source.theoryIso.hom.hom
    inv := e.val.source.theoryIso.inv.hom
    hom_inv_id := ObjectProperty.isoHom_inv_id_hom e.val.source.theoryIso
    inv_hom_id := ObjectProperty.isoInv_hom_id_hom e.val.source.theoryIso }
  let β : T ≅ T' := {
    hom := e.val.target.theoryIso.hom.hom
    inv := e.val.target.theoryIso.inv.hom
    hom_inv_id := ObjectProperty.isoHom_inv_id_hom e.val.target.theoryIso
    inv_hom_id := ObjectProperty.isoInv_hom_id_hom e.val.target.theoryIso }
  let a : Interpretation S S' := Quotient.out α.hom
  let b : Interpretation T T' := Quotient.out β.hom
  have ha : Theory.ofInterpretation a = α.hom := Quotient.out_eq α.hom
  have hb : Theory.ofInterpretation b = β.hom := Quotient.out_eq β.hom
  have q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j :=
    congrArg (fun f => f.hom) e.property.choose
  have hs : e.val.source.theoryIso = ObjectProperty.isoMk _ α := by
    apply Iso.ext
    rfl
  have ht : e.val.target.theoryIso = ObjectProperty.isoMk _ β := by
    apply Iso.ext
    rfl
  let f := boundedModeComparisonEquiv α β ha hb H K q
  let original := f.symm ⟨e, hs, ht⟩
  refine ⟨α, β, a, b, ha, hb, q, original, ?_⟩
  exact congrArg Subtype.val (f.apply_symm_apply ⟨e, hs, ht⟩)


/-- The actual scheme coefficient functor on the same total mode, obtained
from the already constructed family rather than a new coefficient action. -/
def polynomialModeCoefficientChange {Y : Scheme.{u}} (f : Y ⟶ X) :
    TotalCategory ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor') ⥤
      TotalCategory ((LocallyFreePolynomialModels.schemeRows.row (op Y)).toPseudoFunctor') :=
  Pseudofunctor.CoGrothendieck.map
    (LocallyFreePolynomialModels.schemeCoefficientFamily.map f.op.toLoc)

/-- The original coefficient strong transformation reads every native total
Hom by its own component functor followed by its original interchange cell.
All total objects and the entire Hom are variables before bounded inputs occur. -/
private theorem polynomialModeNativeCoefficientChange_state
    {Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (h : M ⟶ N) :
    ((polynomialModeCoefficientChange f).map h).fiber =
      (LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op M.base).map h.fiber ≫
        (LocallyFreePolynomialModels.schemeCoefficientFamily.interchange f.op h.base).hom.app N.fiber := by
  exact Pseudofunctor.CoGrothendieck.map_map_fiber
    (LocallyFreePolynomialModels.schemeCoefficientFamily.map f.op.toLoc) h

/-- Every original H is read at the exact base and fiber projections of its
actual producer, followed by that producer's original χ. These projections
are the original i, boundedChangeHomEquiv i A B H and ofBounded B; their
carrier readout is the existing boundedChangeHomEquiv_onSort theorem. -/
theorem polynomialModeCoefficientChange_state {Y : Scheme.{u}} (f : Y ⟶ X) :
    ((polynomialModeCoefficientChange f).map (boundedModeChange i A B H)).fiber =
      (LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op
        (boundedModeObject A).base).map (boundedModeChange i A B H).fiber ≫
        (LocallyFreePolynomialModels.schemeCoefficientFamily.interchange f.op
          (boundedModeChange i A B H).base).hom.app (boundedModeObject B).fiber := by
  exact polynomialModeNativeCoefficientChange_state f (boundedModeChange i A B H)

/-- The original composition readout is applied in the stored category of
an arbitrary actual theory row, before any bounded model is instantiated. -/
private theorem polynomialModeNativeComposition_onSort
    {Y : Scheme.{u}} (P : PolynomialTheory.{u})
    {U V W : (LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P)}
    (k : U ⟶ V) (l : V ⟶ W) (r : P.obj.signature.SortType) :
    (@CategoryStruct.comp
      ((LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P))
      ((LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P)).str.toCategoryStruct
      U V W k l).onSort r = k.onSort r ≫ l.onSort r := by
  exact LocallyFreePolynomialModels.comp_onSort k l r

/-- Equality transport has the existing carrier readout in the stored
category of an arbitrary actual row; its native endpoints remain variables. -/
private theorem polynomialModeNativeTransport_onSort
    {Y : Scheme.{u}} (P : PolynomialTheory.{u})
    {U V : (LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P)}
    (same : U = V) (r : P.obj.signature.SortType) :
    (@eqToHom
      ((LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P))
      ((LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P)).str.toCategoryStruct
      U V same).onSort r =
      eqToHom (congrArg (fun Z :
        (LocallyFreePolynomialModels.schemeRows.row (op Y)).obj (op P) =>
          Z.str.carrier r) same) := by
  exact LocallyFreePolynomialModels.eqToHom_onSort same r

/-- Every native total Hom has the original pulled carrier map after its
actual coefficient change. The heterogeneous equality retains the forced
carrier identification supplied by χ for arbitrary quotient-theory arrows. -/
private theorem polynomialModeNativeCoefficientChange_onSort
    {Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : TotalCategory
      ((LocallyFreePolynomialModels.schemeRows.row (op X)).toPseudoFunctor')}
    (h : M ⟶ N) (s : M.base.obj.signature.SortType) :
    HEq (((polynomialModeCoefficientChange f).map h).fiber.onSort s)
      ((Scheme.Modules.pullback f).map (h.fiber.onSort s)) := by
  have state := polynomialModeNativeCoefficientChange_state f h
  have component := congrArg
    (fun k :
      (LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op M.base).obj M.fiber ⟶
      (LocallyFreePolynomialModels.schemeCoefficientFamily.theoryPullback (op Y) h.base).obj
        ((LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op N.base).obj N.fiber) =>
      k.onSort s) state
  simp only [LocallyFreePolynomialModels.schemeCoefficientFamily_interchange,
    eqToIso.hom, CategoryTheory.eqToHom_app] at component
  simp only [polynomialModeNativeComposition_onSort (Y := Y),
    polynomialModeNativeTransport_onSort (Y := Y)] at component
  have mapped :
      ((LocallyFreePolynomialModels.schemeCoefficientFamily.coefficientChange f.op M.base).map
        h.fiber).onSort s = (Scheme.Modules.pullback f).map (h.fiber.onSort s) :=
    LocallyFreePolynomialModels.Hom.pullback_onSort f h.fiber s
  have values := heq_of_eq component
  simp only [CategoryTheory.heq_comp_eqToHom_iff] at values
  exact values.trans (heq_of_eq mapped)

/-- Coefficient change pulls back the entire state map of the original bounded
producer. The existing boundedChangeHomEquiv_onSort identifies this producer
with the original H at every sort. -/
theorem polynomialModeCoefficientChange_onSort {Y : Scheme.{u}} (f : Y ⟶ X)
    (s : (boundedModeObject A).base.obj.signature.SortType) :
    (((polynomialModeCoefficientChange f).map (boundedModeChange i A B H)).fiber).onSort s =
      (Scheme.Modules.pullback f).map ((boundedModeChange i A B H).fiber.onSort s) := by
  exact eq_of_heq
    (polynomialModeNativeCoefficientChange_onSort (X := X) (Y := Y) f
      (boundedModeChange i A B H) s)


/-- All original comparisons, including their inverse square, are
transported by the same whole coefficient functor on actual mode arrows. -/
def SheafPolynomialChangeComparison.coefficientModeArrowIso
    (c : SheafPolynomialChangeComparison α β ha hb H K q)
    {Y : Scheme.{u}} (f : Y ⟶ X) :
    Arrow.mk ((polynomialModeCoefficientChange f).map (boundedModeChange i A B H)) ≅
      Arrow.mk ((polynomialModeCoefficientChange f).map (boundedModeChange j A' B' K)) :=
  (polynomialModeCoefficientChange f).mapArrow.mapIso
    (c.toModeArrowIso α β ha hb H K q)


end WholeModeComparisons

end SHIGURE.PolynomialRealizations
