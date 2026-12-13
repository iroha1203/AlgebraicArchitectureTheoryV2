import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedPinValues

/-! # The original index acts on every original named pin of the descended object

## Implementation notes

Each mark is read as a full module map from the free module of its prescribed
rank. The disjoint sum preserves the distinction among shared-source,
shared-target, fixed-reduct, and retained-parameter names.
-/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise

variable {I : Type u} [Groupoid.{u} I]

/-- The specified index action preserves the original names of a given arity. -/
def namesAtArity (R : RankedLabels (I := I)) (n : ℕ) : I ⥤ Type u where
  obj i := {p : R.labels.obj i // R.rank i p = n}
  map f p := ⟨R.labels.map f p.val, (R.rank_map f p.val).trans p.property⟩
  map_id i := by
    funext p
    exact Subtype.ext (congrFun (R.labels.map_id i) p.val)
  map_comp f g := by
    funext p
    exact Subtype.ext (congrFun (R.labels.map_comp f g) p.val)

/-- For Definition 8.5, keep the two families of mark names distinct as the translation groupoid
acts on each. -/
private def sumNames (A B : I ⥤ Type u) : I ⥤ Type u where
  obj i := A.obj i ⊕ B.obj i
  map f := Sum.map (A.map f) (B.map f)
  map_id i := by
    funext p
    cases p with
    | inl p => exact congrArg Sum.inl (congrFun (A.map_id i) p)
    | inr p => exact congrArg Sum.inr (congrFun (B.map_id i) p)
  map_comp f g := by
    funext p
    cases p with
    | inl p => exact congrArg Sum.inl (congrFun (A.map_comp f g) p)
    | inr p => exact congrArg Sum.inr (congrFun (B.map_comp f g) p)

variable {k : Type u} [CommRing k]
  {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = Q} {X : Scheme.{u}} {O : I → Type w}
  {N : Diagrams (X := X) (same := same) O}

/-- Combine two families of native marks with a disjoint sum of their names. -/
def combinePins (A B : NamedPins N) : NamedPins N where
  names n v := sumNames (A.names n v) (B.names n v)
  pin D n v := Sum.elim (A.pin D n v) (B.pin D n v)

/-- Read ranked original marks at their prescribed arity. -/
def fromRankedPins (names : Q.Vertex → RankedLabels (I := I))
    (pin : ∀ (D : Σ i, O i) (v : Q.Vertex) (p : (names v).labels.obj D.1),
      PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf X ((names v).rank D.1 p))
        ((N.diagram D.1 D.2).obj ((Quotient.functor Q.NamedRelation).obj v))) :
    NamedPins N where
  names n v := namesAtArity (names v) n
  pin D n v p := by
    rcases p with ⟨p, arity⟩
    subst n
    exact pin D v p

/-- Read a native pin's sort in the corresponding indexed vertex theory. -/
abbrev normalizedPinPosition (D : Σ i, O i) (v : Q.Vertex) {n : ℕ}
    (p : PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf X n)
      ((N.diagram D.1 D.2).obj ((Quotient.functor Q.NamedRelation).obj v))) :=
  cast (congrArg (fun A => A.obj.signature.SortType) (N.vertexTheory D.1 D.2 v)) p.1

/-- Original pins retain their specified sort positions under the original
index action, independently of whether any state comparison preserves them. -/
def PinsRespectIndex (J : OriginalTheoryIndex P Q same) (pins : NamedPins N) : Prop :=
  ∀ (D E : Σ i, O i) (φ : D.1 ⟶ E.1) n v (p : (pins.names n v).obj D.1),
    Theory.sortMap (J.map φ v).hom (normalizedPinPosition D v (pins.pin D n v p)) =
      normalizedPinPosition E v (pins.pin E n v ((pins.names n v).map φ p))

/-- The disjoint sum preserves indexed sort positions when both families do. -/
theorem combinePins_respectsIndex (J : OriginalTheoryIndex P Q same)
    {A B : NamedPins N} (ha : PinsRespectIndex J A) (hb : PinsRespectIndex J B) :
    PinsRespectIndex J (combinePins A B) := by
  intro D E φ n v p
  cases p with
  | inl p => exact ha D E φ n v p
  | inr p => exact hb D E φ n v p

/-- Use the declared arity equality to read the original sort when checking Definition 8.5 index
compatibility. -/
private theorem fromRankedPins_position (names : Q.Vertex → RankedLabels (I := I))
    (pin : ∀ (D : Σ i, O i) (v : Q.Vertex) (p : (names v).labels.obj D.1),
      PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf X ((names v).rank D.1 p))
        ((N.diagram D.1 D.2).obj ((Quotient.functor Q.NamedRelation).obj v)))
    (D : Σ i, O i) (n : ℕ) (v : Q.Vertex) (p : ((namesAtArity (names v) n).obj D.1)) :
    normalizedPinPosition D v ((fromRankedPins names pin).pin D n v p) =
      normalizedPinPosition D v (pin D v p.val) := by
  rcases p with ⟨p, arity⟩
  subst n
  rfl

/-- The ranked pins respect the index when their given sort positions follow its sort action. -/
theorem fromRankedPins_respectsIndex (J : OriginalTheoryIndex P Q same)
    (names : Q.Vertex → RankedLabels (I := I))
    (pin : ∀ (D : Σ i, O i) (v : Q.Vertex) (p : (names v).labels.obj D.1),
      PolynomialCandidateNativePins.Points (Marked.freeModuleSheaf X ((names v).rank D.1 p))
        ((N.diagram D.1 D.2).obj ((Quotient.functor Q.NamedRelation).obj v)))
    (position : ∀ i v, (names v).labels.obj i → (theoryAtShape (P i) Q (same i) v).obj.signature.SortType)
    (actual : ∀ D v p, normalizedPinPosition D v (pin D v p) = position D.1 v p)
    (sortMap : ∀ {i j} (φ : i ⟶ j) v p, Theory.sortMap (J.map φ v).hom (position i v p) =
      position j v ((names v).labels.map φ p)) :
    PinsRespectIndex J (fromRankedPins names pin) := by
  intro D E φ n v p
  change Theory.sortMap (J.map φ v).hom
    (normalizedPinPosition D v ((fromRankedPins names pin).pin D n v p)) =
      normalizedPinPosition E v ((fromRankedPins names pin).pin E n v
        ((namesAtArity (names v) n).map φ p))
  rw [fromRankedPins_position, fromRankedPins_position, actual, actual]
  exact sortMap φ v p.val

variable (J : OriginalDiagramIndex P Q same) (T : Over (Spec (.of k)))

/-- For Theorem 8.6, place each paired fppf chart family on the common shape to read its descended
marks. -/
private abbrev charts :
    Diagrams (X := T.left) (P := P) (same := same)
      (fun i => Σ C : FppfCover.{u,u} T.left, RawPairwiseGL (P i) T C) :=
  ofPairedCharts (P := P) (same := same) T

/-- Use Definition 8.5 rank preservation to register the full shared frame at each source incidence.
-/
private def sharedSourcePins : NamedPins (charts (P := P) (same := same) T) :=
  fromRankedPins (fun v => J.sharedSource.toRankedLabels J.rank_map v)
    (fun D v p => sharedSourcePinValue (same D.1) D.2.2 v p)

/-- For Definition 8.5, index each interpreted target frame by its own incidence and preserved rank.
-/
private def sharedTargetPins : NamedPins (charts (P := P) (same := same) T) :=
  fromRankedPins (fun v => J.sharedTarget.toRankedLabels J.rank_map v)
    (fun D v p => sharedTargetPinValue (same D.1) D.2.2 v p)

/-- Use the fixed block ranks of Definition 8.5 to include every column of each descended
identification. -/
private def fixedPins : NamedPins (charts (P := P) (same := same) T) :=
  fromRankedPins (fun v => J.fixed.toRankedLabels J.rank_map v)
    (fun D v p => fixedPinValue (same D.1) D.2.2 v p)

/-- For Definition 8.5, encode each retained section as a map from a rank-one source with its
indexed name. -/
private def parameterPins : NamedPins (charts (P := P) (same := same) T) :=
  fromRankedPins (fun v => ⟨J.parameter.toFunctor v, fun _ _ => 1, fun _ _ => rfl⟩)
    (fun D v p => parameterPinValue (same D.1) D.2.2 v p)

/-- The original index and all four families of actual named marks act on
the indexed descent objects. Shared source and target names remain separate. -/
def originalNamedPins : NamedPins (charts (P := P) (same := same) T) :=
  combinePins (sharedSourcePins J T)
    (combinePins (sharedTargetPins J T) (combinePins (fixedPins J T) (parameterPins J T)))

/-- All actual original chart pins follow the declared indexed sort action. -/
theorem originalNamedPins_respectsIndex :
    PinsRespectIndex J.theory (originalNamedPins J T) := by
  apply combinePins_respectsIndex
  · exact fromRankedPins_respectsIndex (N := charts (P := P) (same := same) T) J.theory
      (fun v => J.sharedSource.toRankedLabels J.rank_map v)
      (fun D v p => sharedSourcePinValue (same D.1) D.2.2 v p)
      (fun i v => sharedSourceSort (P i) Q (same i) v)
      (fun D v p => sharedSourcePinValue_position (same D.1) D.2.2 v p)
      (fun {_ _} f v p => J.sharedSource.sort_map f v p)
  apply combinePins_respectsIndex
  · exact fromRankedPins_respectsIndex (N := charts (P := P) (same := same) T) J.theory
      (fun v => J.sharedTarget.toRankedLabels J.rank_map v)
      (fun D v p => sharedTargetPinValue (same D.1) D.2.2 v p)
      (fun i v => sharedTargetSort (P i) Q (same i) v)
      (fun D v p => sharedTargetPinValue_position (same D.1) D.2.2 v p)
      (fun {_ _} f v p => J.sharedTarget.sort_map f v p)
  apply combinePins_respectsIndex
  · exact fromRankedPins_respectsIndex (N := charts (P := P) (same := same) T) J.theory
      (fun v => J.fixed.toRankedLabels J.rank_map v)
      (fun D v p => fixedPinValue (same D.1) D.2.2 v p)
      (fun i v => fixedSort (P i) Q (same i) v)
      (fun D v p => fixedPinValue_position (same D.1) D.2.2 v p)
      (fun {_ _} f v p => J.fixed.sort_map f v p)
  · exact fromRankedPins_respectsIndex (N := charts (P := P) (same := same) T) J.theory
      (fun v => ⟨J.parameter.toFunctor v, fun _ _ => 1, fun _ _ => rfl⟩)
      (fun D v p => parameterPinValue (same D.1) D.2.2 v p)
      (fun i v => parameterSort (P i) Q (same i) v)
      (fun D v p => parameterPinValue_position (same D.1) D.2.2 v p)
      (fun {_ _} f v p => J.parameter.sort_map f v p)

/-- The actual indexed native groupoid preserves every original shared,
fixed and retained-parameter mark under composition and inversion. -/
def originalMarkedGroupoid :=
  markedGroupoid (charts (P := P) (same := same) T) J.theory (originalNamedPins J T)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
