import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialComparisonStateSquare

/-! # Unique descent of whole comparisons at specified global endpoints

## Implementation notes

The raw sheaf square is equivalent to the original native q/κ state square.
Endpoint isomorphisms and their inverses descend by the previously proved
endpoint theorem. Faithful module pullback then reflects the square, so no
global comparison, state-square certificate, or object-effectivity conclusion
is an input. The endpoints themselves are independently given global models.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SHIGURE.SemanticChanges

section EndpointReadout
variable {X Y : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}
  {a : Interpretation S T}

namespace SheafPolynomialEndpointIso

/-- The original local native isomorphism, transported by the actual endpoint
model pullback isomorphisms and actual interpretation functor, as a whole iso. -/
def transportedNativeIso (f : Y ⟶ X)
    (c : SheafPolynomialEndpointIso a (A.pullback f) (B.pullback f))
    (Z : Scheme.{u}) (g : Z ⟶ Y) : A.toModel Z (g ≫ f) ≅ a.pullback.obj (B.toModel Z (g ≫ f)) :=
  (A.pullbackTestModelIso f Z g).symm ≪≫ c.toNativeModelIso Z g ≪≫
    a.pullback.mapIso (B.pullbackTestModelIso f Z g)

/-- Recovery of original sheaf isomorphisms recovers the entire transported
native isomorphism, including its inverse, on every further local test. -/
theorem nativeIso_recovery (c : SheafPolynomialEndpointIso a A B) (f : Y ⟶ X)
    (localIso : SheafPolynomialEndpointIso a (A.pullback f) (B.pullback f))
    (recovers : ∀ s, (Scheme.Modules.pullback f).mapIso (c.onSort s) = localIso.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    c.toNativeModelIso Z (g ≫ f) = localIso.transportedNativeIso f Z g := by
  apply Iso.ext
  change (c.toChange.toPrimitiveChange Z (g ≫ f)).comparison.toModelHom =
    SheafPolynomialChange.localNativeHom f localIso.toChange Z g
  exact SheafPolynomialChange.toModelHom_eq_localNativeHom c.toChange f localIso.toChange
    (fun s => congrArg Iso.hom (recovers s)) Z g

/-- The same whole recovery at any representative's original quotient arrow
retains the explicit quotient-model comparison after the actual test comparisons. -/
theorem theoryNativeIso_recovery (c : SheafPolynomialEndpointIso a A B) (f : Y ⟶ X)
    (localIso : SheafPolynomialEndpointIso a (A.pullback f) (B.pullback f))
    (recovers : ∀ s, (Scheme.Modules.pullback f).mapIso (c.onSort s) = localIso.onSort s)
    (t : S ⟶ T) (ha : Theory.ofInterpretation a = t) (Z : Scheme.{u}) (g : Z ⟶ Y) :
    c.toTheoryNativeIso t ha Z (g ≫ f) = localIso.transportedNativeIso f Z g ≪≫
      eqToIso (polynomialRepresentativeModelEq t a ha (B.toModel Z (g ≫ f))) :=
  congrArg (fun e => e ≪≫ eqToIso (polynomialRepresentativeModelEq t a ha (B.toModel Z (g ≫ f))))
    (nativeIso_recovery c f localIso recovers Z g)

end SheafPolynomialEndpointIso
end EndpointReadout

section FourEndpoints
variable {X : Scheme.{u}} {S T S' T' : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
  [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {m' : S'.signature.SortType → ℕ} {n' : T'.signature.SortType → ℕ}
  {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
  {dA' : SheafPolynomialDegreeBounds S'.signature} {dB' : SheafPolynomialDegreeBounds T'.signature}
  {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}
  {A' : SheafPolynomialModel X S' m' dA'} {B' : SheafPolynomialModel X T' n' dB'}
  {a : Interpretation S S'} {b : Interpretation T T'}
  {i : Interpretation S T} {j : Interpretation S' T'}
  {α : S ≅ S'} {β : T ≅ T'}
  {ha : Theory.ofInterpretation a = α.hom} {hb : Theory.ofInterpretation b = β.hom}
  {H : SheafPolynomialChange i A B} {K : SheafPolynomialChange j A' B'}
  {q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j}

namespace SheafPolynomialChangeComparison

/-- All native comparison values recover the complete raw module square;
quasi-coherence is generated from the original source rank condition. -/
theorem rawSquare (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    SheafPolynomialRawComparisonSquare α β ha hb H K q c.val := by
  intro s
  apply moduleMap_eq_of_all_test_points (A.carrierRank s).1.quasiCoherent
  intro Y g x
  exact (polynomialComparison_stateSquare_iff_points α β ha hb H K q c.val Y g).1
    (c.property Y g) s x

/-- A raw square constructs the comparison with its original theory equation
and actual native compositors, through the already proved state-square bridge. -/
def ofRawSquare
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    (square : SheafPolynomialRawComparisonSquare α β ha hb H K q c) :
    SheafPolynomialChangeComparison α β ha hb H K q :=
  ⟨c, polynomialComparison_stateSquare_of_raw α β ha hb H K q c square⟩

/-- The raw-square construction recovers the complete original comparison. -/
@[simp] theorem ofRawSquare_roundtrip (c : SheafPolynomialChangeComparison α β ha hb H K q) :
    ofRawSquare c.val c.rawSquare = c := Subtype.ext rfl

/-- Actual module pullback transports the raw square, retaining the canonical
sort-equality morphism and the originally recovered local sheaf components. -/
private theorem rawSquare_pullback
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (LH : SheafPolynomialChange i (A.pullback f) (B.pullback f))
    (LK : SheafPolynomialChange j (A'.pullback f) (B'.pullback f))
    (localPair : SheafPolynomialEndpointIso a (A.pullback f) (A'.pullback f) ×
      SheafPolynomialEndpointIso b (B.pullback f) (B'.pullback f))
    (rh : ∀ s, (Scheme.Modules.pullback f).map (H.onSort s) = LH.onSort s)
    (rk : ∀ s, (Scheme.Modules.pullback f).map (K.onSort s) = LK.onSort s)
    (rs : ∀ s, (Scheme.Modules.pullback f).mapIso (c.1.onSort s) = localPair.1.onSort s)
    (rt : ∀ s, (Scheme.Modules.pullback f).mapIso (c.2.onSort s) = localPair.2.onSort s)
    (square : SheafPolynomialRawComparisonSquare α β ha hb LH LK q localPair)
    (s : S.signature.SortType) :
    (Scheme.Modules.pullback f).map (H.onSort s ≫ (c.2.onSort (i.onSort s)).hom) =
      (Scheme.Modules.pullback f).map
        (((c.1.onSort s).hom ≫ K.onSort (a.onSort s)) ≫
          eqToHom (congrArg B'.str.carrier (polynomialComparisonSortEq α β ha hb q s).symm)) := by
  have sourceRecovery : (Scheme.Modules.pullback f).map (c.1.onSort s).hom =
      (localPair.1.onSort s).hom := congrArg Iso.hom (rs s)
  have targetRecovery : (Scheme.Modules.pullback f).map (c.2.onSort (i.onSort s)).hom =
      (localPair.2.onSort (i.onSort s)).hom := congrArg Iso.hom (rt (i.onSort s))
  simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
  rw [rh s, rk (a.onSort s), sourceRecovery, targetRecovery]
  exact square s

/-- Original compatible local comparisons descend uniquely between already
given global changes. Forward and inverse whole endpoint isomorphisms are
recovered, and the original q/κ square is generated by faithful flatness. -/
theorem existsUnique_of_fppf (cover : FppfCover.{u,v} X)
    (LH : ∀ r, SheafPolynomialChange i (A.pullback (cover.f r)) (B.pullback (cover.f r)))
    (LK : ∀ r, SheafPolynomialChange j (A'.pullback (cover.f r)) (B'.pullback (cover.f r)))
    (rh : ∀ r s, (Scheme.Modules.pullback (cover.f r)).map (H.onSort s) = (LH r).onSort s)
    (rk : ∀ r s, (Scheme.Modules.pullback (cover.f r)).map (K.onSort s) = (LK r).onSort s)
    (C : ∀ r, SheafPolynomialChangeComparison α β ha hb (LH r) (LK r) q)
    (sourceCompatible : ∀ s {Y : Scheme.{u}} (t : Y ⟶ X) {r l : cover.I₀}
      (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
      (hp : p ≫ cover.f r = t) (hv : v ≫ cover.f l = t),
      (Scheme.Modules.pullback p).map (((C r).val.1.onSort s).hom) ≫
          RealizationFamilies.canonicalModuleTransition cover (A'.str.carrier (a.onSort s))
            (A'.carrierRank (a.onSort s)).1.quasiCoherent t p v hp hv =
        RealizationFamilies.canonicalModuleTransition cover (A.str.carrier s)
            (A.carrierRank s).1.quasiCoherent t p v hp hv ≫
          (Scheme.Modules.pullback v).map (((C l).val.1.onSort s).hom))
    (targetCompatible : ∀ s {Y : Scheme.{u}} (t : Y ⟶ X) {r l : cover.I₀}
      (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
      (hp : p ≫ cover.f r = t) (hv : v ≫ cover.f l = t),
      (Scheme.Modules.pullback p).map (((C r).val.2.onSort s).hom) ≫
          RealizationFamilies.canonicalModuleTransition cover (B'.str.carrier (b.onSort s))
            (B'.carrierRank (b.onSort s)).1.quasiCoherent t p v hp hv =
        RealizationFamilies.canonicalModuleTransition cover (B.str.carrier s)
            (B.carrierRank s).1.quasiCoherent t p v hp hv ≫
          (Scheme.Modules.pullback v).map (((C l).val.2.onSort s).hom)) :
    ∃! c : SheafPolynomialChangeComparison α β ha hb H K q,
      (∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso (c.val.1.onSort s) = (C r).val.1.onSort s) ∧
      (∀ r s, (Scheme.Modules.pullback (cover.f r)).mapIso (c.val.2.onSort s) = (C r).val.2.onSort s) := by
  obtain ⟨sourceIso, hs, uniqueSource⟩ :=
    SheafPolynomialEndpointIso.existsUnique_of_fppf a cover (fun r => (C r).val.1) sourceCompatible
  obtain ⟨targetIso, ht, uniqueTarget⟩ :=
    SheafPolynomialEndpointIso.existsUnique_of_fppf b cover (fun r => (C r).val.2) targetCompatible
  have square : SheafPolynomialRawComparisonSquare α β ha hb H K q (sourceIso, targetIso) := by
    intro s
    apply RealizationFamilies.quasiCoherentMap_eq_of_fppf cover
      (A.carrierRank s).1.quasiCoherent (B'.carrierRank (b.onSort (i.onSort s))).1.quasiCoherent
    intro r
    exact rawSquare_pullback (sourceIso, targetIso) (cover.f r) (LH r) (LK r) (C r).val
      (rh r) (rk r) (hs r) (ht r) (C r).rawSquare s
  let c := ofRawSquare (sourceIso, targetIso) square
  refine ⟨c, ⟨hs, ht⟩, ?_⟩
  intro e he
  apply ext
  apply Prod.ext
  · exact uniqueSource e.val.1 he.1
  · exact uniqueTarget e.val.2 he.2

/-- Whole endpoint-isomorphism recovery includes the actual inverse sheaf
maps, so inverse comparisons are retained without an invertible-change premise. -/
theorem recovery_inverse {Y : Scheme.{u}} (f : Y ⟶ X)
    (c : SheafPolynomialChangeComparison α β ha hb H K q)
    (localSource : SheafPolynomialEndpointIso a (A.pullback f) (A'.pullback f))
    (recovers : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.1.onSort s) = localSource.onSort s)
    (s : S.signature.SortType) :
    (Scheme.Modules.pullback f).map (c.val.1.onSort s).inv = (localSource.onSort s).inv :=
  congrArg Iso.inv (recovers s)

/-- The actual four-isomorphism data recovered from the original local
endpoint isomorphisms on a further test, with the quotient comparisons retained. -/
def localEndpointData (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (localPair : SheafPolynomialEndpointIso a (A.pullback f) (A'.pullback f) ×
      SheafPolynomialEndpointIso b (B.pullback f) (B'.pullback f))
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    SetTotalComparisonData (TotalModel.ofModel S (A.toModel Z (g ≫ f)))
      (TotalModel.ofModel T (B.toModel Z (g ≫ f)))
      (TotalModel.ofModel S' (A'.toModel Z (g ≫ f)))
      (TotalModel.ofModel T' (B'.toModel Z (g ≫ f))) :=
  ⟨α, β,
    localPair.1.transportedNativeIso f Z g ≪≫
      eqToIso (polynomialRepresentativeModelEq α.hom a ha (A'.toModel Z (g ≫ f))),
    localPair.2.transportedNativeIso f Z g ≪≫
      eqToIso (polynomialRepresentativeModelEq β.hom b hb (B'.toModel Z (g ≫ f)))⟩

/-- Whole local-isomorphism recovery restores the full original α/β/model
dependent sum, rather than just a set of pointwise forward components. -/
theorem native_endpoint_data_recovery (c : SheafPolynomialChangeComparison α β ha hb H K q)
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (localPair : SheafPolynomialEndpointIso a (A.pullback f) (A'.pullback f) ×
      SheafPolynomialEndpointIso b (B.pullback f) (B'.pullback f))
    (rs : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.1.onSort s) = localPair.1.onSort s)
    (rt : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.2.onSort s) = localPair.2.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    polynomialComparisonTestData α β ha hb c.val Z (g ≫ f) =
      localEndpointData α β ha hb f localPair Z g := by
  change (⟨α, β, c.val.1.toTheoryNativeIso α.hom ha Z (g ≫ f),
    c.val.2.toTheoryNativeIso β.hom hb Z (g ≫ f)⟩ :
    SetTotalComparisonData (TotalModel.ofModel S (A.toModel Z (g ≫ f)))
      (TotalModel.ofModel T (B.toModel Z (g ≫ f)))
      (TotalModel.ofModel S' (A'.toModel Z (g ≫ f)))
      (TotalModel.ofModel T' (B'.toModel Z (g ≫ f)))) = _
  rw [SheafPolynomialEndpointIso.theoryNativeIso_recovery (A := A) (B := A') (a := a)
      c.val.1 f localPair.1 rs α.hom ha Z g,
    SheafPolynomialEndpointIso.theoryNativeIso_recovery (A := B) (B := B') (a := b)
      c.val.2 f localPair.2 rt β.hom hb Z g]
  rfl

/-- Reverse classification of the descended whole native arrow isomorphism
recovers precisely the original local endpoint comparisons with their actual transports. -/
theorem toArrowIso_local_readout (c : SheafPolynomialChangeComparison α β ha hb H K q)
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (localPair : SheafPolynomialEndpointIso a (A.pullback f) (A'.pullback f) ×
      SheafPolynomialEndpointIso b (B.pullback f) (B'.pullback f))
    (rs : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.1.onSort s) = localPair.1.onSort s)
    (rt : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.2.onSort s) = localPair.2.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    ((setTotalComparisonArrowIsoEquiv _ _).symm (c.toArrowIso Z (g ≫ f))).val =
      localEndpointData α β ha hb f localPair Z g :=
  (c.toArrowIso_endpointData Z (g ≫ f)).trans (native_endpoint_data_recovery c f localPair rs rt Z g)

/-- Dependent inverse arrows are recovered along equality of the full
original endpoint sum, including its original theory isomorphisms. -/
private theorem endpoint_inverse_heq {X₀ X₁ Y₀ Y₁ : TotalModel.{u}}
    {d e : SetTotalComparisonData X₀ X₁ Y₀ Y₁} (h : d = e) :
    HEq d.2.2.1.inv e.2.2.1.inv ∧ HEq d.2.2.2.inv e.2.2.2.inv := by
  subst e
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Both complete native inverse state arrows of the original local
comparison are recovered, with dependent theory transports explicitly retained. -/
theorem toArrowIso_local_inverse_readout (c : SheafPolynomialChangeComparison α β ha hb H K q)
    {Y : Scheme.{u}} (f : Y ⟶ X)
    (localPair : SheafPolynomialEndpointIso a (A.pullback f) (A'.pullback f) ×
      SheafPolynomialEndpointIso b (B.pullback f) (B'.pullback f))
    (rs : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.1.onSort s) = localPair.1.onSort s)
    (rt : ∀ s, (Scheme.Modules.pullback f).mapIso (c.val.2.onSort s) = localPair.2.onSort s)
    (Z : Scheme.{u}) (g : Z ⟶ Y) :
    HEq (((setTotalComparisonArrowIsoEquiv _ _).symm (c.toArrowIso Z (g ≫ f))).val.2.2.1.inv)
        ((localEndpointData α β ha hb f localPair Z g).2.2.1.inv) ∧
      HEq (((setTotalComparisonArrowIsoEquiv _ _).symm (c.toArrowIso Z (g ≫ f))).val.2.2.2.inv)
        ((localEndpointData α β ha hb f localPair Z g).2.2.2.inv) :=
  endpoint_inverse_heq (toArrowIso_local_readout c f localPair rs rt Z g)

end SheafPolynomialChangeComparison
end FourEndpoints
end SHIGURE.PolynomialRealizations
