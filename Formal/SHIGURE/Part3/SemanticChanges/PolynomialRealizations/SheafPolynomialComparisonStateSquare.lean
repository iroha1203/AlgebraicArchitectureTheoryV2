import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons

/-! # Actual carrier squares and the original total comparison equation

The original theory isomorphisms, their quotient representatives, the theory
square and both native compositors are retained. Abstract heterogeneous
transport lemmas normalize their actual carrier values before specializing
to module points. No comparison category or extra preservation premise is added.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SHIGURE.SemanticChanges

/-- Equality transport does not alter the original heterogeneous value. -/
private theorem transport_heq {P Q : Type v} (p : P = Q) (x : P) :
    HEq (cast p x) x := by
  cases p
  rfl

/-- A transported equality is exactly heterogeneous equality of the original values. -/
private theorem transport_eq_iff_heq {P Q : Type v} (p : P = Q) (x : P) (y : Q) :
    cast p x = y ↔ HEq x y := by
  cases p
  exact heq_iff_eq.symm

/-- A dependent family of functions carries an original heterogeneous input equality. -/
private theorem dependent_apply_heq {I : Type u} {P Q : I → Type v}
    (f : ∀ t, P t → Q t) {r s : I} (p : r = s) {x : P r} {y : P s}
    (same : HEq x y) : HEq (f r x) (f s y) := by
  cases p
  cases same
  rfl

/-- A sort transport on actual module points is the pulled-back carrier equality map. -/
private theorem modulePoint_cast {X : Scheme.{u}} {I : Type u} (E : I → X.Modules)
    {r s : I} (p : r = s) {Y : Scheme.{u}} (g : Y ⟶ X)
    (x : ModulePoint (E r) g) :
    cast (congrArg (fun t => ModulePoint (E t) g) p) x =
      x ≫ (Scheme.Modules.pullback g).map (eqToHom (congrArg E p)) := by
  cases p
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, cast_eq]

/-- Acting by two original sheaf maps is acting by their whole composite. -/
private theorem point_map_comp {X : Scheme.{u}} {E F G : X.Modules}
    (f : E ⟶ F) (h : F ⟶ G) {Y : Scheme.{u}} (g : Y ⟶ X)
    (x : ModulePoint E g) :
    (x ≫ (Scheme.Modules.pullback g).map f) ≫ (Scheme.Modules.pullback g).map h =
      x ≫ (Scheme.Modules.pullback g).map (f ≫ h) := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc]

/-- The raw transported sheaf equation is the original heterogeneous point equation. -/
private theorem point_square_iff_heq {X : Scheme.{u}} {I : Type u}
    (E : I → X.Modules) {r s : I} (p : r = s) {F : X.Modules}
    (l : F ⟶ E s) (h : F ⟶ E r) {Y : Scheme.{u}} (g : Y ⟶ X)
    (x : ModulePoint F g) :
    (x ≫ (Scheme.Modules.pullback g).map l =
      x ≫ (Scheme.Modules.pullback g).map (h ≫ eqToHom (congrArg E p))) ↔
      HEq (x ≫ (Scheme.Modules.pullback g).map h)
        (x ≫ (Scheme.Modules.pullback g).map l) := by
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
  rw [← modulePoint_cast E p g (x ≫ (Scheme.Modules.pullback g).map h)]
  exact eq_comm.trans (transport_eq_iff_heq _ _ _)

section Endpoints
variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
  {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}
  {a : Interpretation S T}

/-- The quotient-representative transport retains the original endpoint map value. -/
private theorem theoryNativeIso_hom_heq (c : SheafPolynomialEndpointIso a A B)
    (f : S ⟶ T) (ha : Theory.ofInterpretation a = f)
    (Y : Scheme.{u}) (g : Y ⟶ X) (s : S.signature.SortType)
    (x : ModulePoint (A.str.carrier s) g) :
    HEq ((c.toTheoryNativeIso f ha Y g).hom.hom.onSort s x)
      (x ≫ (Scheme.Modules.pullback g).map (c.onSort s).hom) := by
  simp only [SheafPolynomialEndpointIso.toTheoryNativeIso, Iso.trans_hom, eqToIso.hom,
    Model.comp_apply, Model.eqToHom_apply, SheafPolynomialEndpointIso.toNativeModelIso_hom_apply]
  exact transport_heq _ _

end Endpoints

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

omit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  [IsEmpty S'.signature.Rel] [IsEmpty S'.signature.Partial]
  [IsEmpty T'.signature.Rel] [IsEmpty T'.signature.Partial] in
/-- The original quotient theory square gives the exact original target-sort equality. -/
theorem polynomialComparisonSortEq (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
    (s : S.signature.SortType) : b.onSort (i.onSort s) = j.onSort (a.onSort s) := by
  have h := congrFun (congrArg Theory.sortMap q) s
  rw [← ha, ← hb] at h
  simpa only [Theory.sortMap_comp, Theory.sortMap_ofInterpretation, Function.comp_apply] using h

/-- The original sheaf components satisfy their literal square, with the actual
sort transport forced by the original theory equation. -/
def SheafPolynomialRawComparisonSquare (α : S ≅ S') (β : T ≅ T')
    (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
    (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
    (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
    (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B') : Prop :=
  ∀ s, H.onSort s ≫ (c.2.onSort (i.onSort s)).hom =
    ((c.1.onSort s).hom ≫ K.onSort (a.onSort s)) ≫
      eqToHom (congrArg B'.str.carrier (polynomialComparisonSortEq α β ha hb q s).symm)

variable (α : S ≅ S') (β : T ≅ T')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (H : SheafPolynomialChange i A B) (K : SheafPolynomialChange j A' B')
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
  (c : SheafPolynomialEndpointIso a A A' × SheafPolynomialEndpointIso b B B')

/-- The actual left compositor reads the whole original state and target endpoint maps. -/
private theorem comparison_left_heq (Y : Scheme.{u}) (g : Y ⟶ X)
    (s : S.signature.SortType) (x : ModulePoint (A.str.carrier s) g) :
    HEq (((polynomialComparisonTestData α β ha hb c Y g).leftState
      (H.toPrimitiveChange Y g).comparison.toTotalHom).hom.onSort s x)
      (x ≫ (Scheme.Modules.pullback g).map
        (H.onSort s ≫ (c.2.onSort (i.onSort s)).hom)) := by
  rw [SetTotalComparisonData.leftState_primitive_apply]
  exact (transport_heq _ _).trans ((transport_heq _ _).trans
    ((theoryNativeIso_hom_heq c.2 β.hom hb Y g (i.onSort s)
      (x ≫ (Scheme.Modules.pullback g).map (H.onSort s))).trans
        (heq_of_eq (point_map_comp _ _ g x))))

/-- The other actual compositor reads the original source endpoint and target state maps. -/
private theorem comparison_right_heq (Y : Scheme.{u}) (g : Y ⟶ X)
    (s : S.signature.SortType) (x : ModulePoint (A.str.carrier s) g) :
    HEq (((polynomialComparisonTestData α β ha hb c Y g).rightState
      (K.toPrimitiveChange Y g).comparison.toTotalHom).hom.onSort s x)
      (x ≫ (Scheme.Modules.pullback g).map
        ((c.1.onSort s).hom ≫ K.onSort (a.onSort s))) := by
  rw [SetTotalComparisonData.rightState_primitive_apply]
  have sorts : Theory.sortMap α.hom s = a.onSort s := by
    rw [← ha]
    rfl
  have point : HEq
      (cast (Theory.modelPullback_carrier α.hom (A'.toModel Y g) s)
        ((c.1.toTheoryNativeIso α.hom ha Y g).hom.hom.onSort s x))
      (x ≫ (Scheme.Modules.pullback g).map (c.1.onSort s).hom) :=
    (transport_heq _ _).trans (theoryNativeIso_hom_heq c.1 α.hom ha Y g s x)
  exact (transport_heq _ _).trans ((transport_heq _ _).trans
    ((dependent_apply_heq
      (fun t (y : ModulePoint (A'.str.carrier t) g) =>
        y ≫ (Scheme.Modules.pullback g).map (K.onSort t)) sorts point).trans
          (heq_of_eq (point_map_comp _ _ g x))))

/-- The native q/κ state square on each original test is exactly the literal
pointwise action of the raw sheaf square on every original source carrier. -/
theorem polynomialComparison_stateSquare_iff_points (Y : Scheme.{u}) (g : Y ⟶ X) :
    (polynomialComparisonTestData α β ha hb c Y g).StateSquare
      (H.toPrimitiveChange Y g).comparison.toTotalHom
      (K.toPrimitiveChange Y g).comparison.toTotalHom q ↔
    ∀ (s : S.signature.SortType) (x : ModulePoint (A.str.carrier s) g),
      x ≫ (Scheme.Modules.pullback g).map (H.onSort s ≫ (c.2.onSort (i.onSort s)).hom) =
        x ≫ (Scheme.Modules.pullback g).map
          (((c.1.onSort s).hom ≫ K.onSort (a.onSort s)) ≫
            eqToHom (congrArg B'.str.carrier (polynomialComparisonSortEq α β ha hb q s).symm)) := by
  rw [SetTotalComparisonData.stateSquare_iff_forall]
  constructor
  · intro state s x
    apply (point_square_iff_heq B'.str.carrier
      (polynomialComparisonSortEq α β ha hb q s).symm _ _ g x).2
    have native := (transport_eq_iff_heq _ _ _).1 (state s x)
    exact (comparison_right_heq α β ha hb K c Y g s x).symm.trans
      (native.trans (comparison_left_heq α β ha hb H c Y g s x))
  · intro points s x
    apply (transport_eq_iff_heq _ _ _).2
    have raw := (point_square_iff_heq B'.str.carrier
      (polynomialComparisonSortEq α β ha hb q s).symm _ _ g x).1 (points s x)
    exact (comparison_right_heq α β ha hb K c Y g s x).trans
      (raw.trans (comparison_left_heq α β ha hb H c Y g s x).symm)

/-- A whole raw sheaf square gives the original native state square on all tests,
retaining the actual q and both κ transports rather than adding a new certificate. -/
theorem polynomialComparison_stateSquare_of_raw
    (square : SheafPolynomialRawComparisonSquare α β ha hb H K q c) :
    ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      (polynomialComparisonTestData α β ha hb c Y g).StateSquare
        (H.toPrimitiveChange Y g).comparison.toTotalHom
        (K.toPrimitiveChange Y g).comparison.toTotalHom q := by
  intro Y g
  apply (polynomialComparison_stateSquare_iff_points α β ha hb H K q c Y g).2
  intro s x
  exact congrArg (fun h => x ≫ (Scheme.Modules.pullback g).map h) (square s)

end FourEndpoints
end SHIGURE.PolynomialRealizations
