import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialDiagrams
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialTermShape

/-! # Typed carrier and frame equations for finite free diagrams

## Implementation notes

The frame has a fixed external codomain. Its inverse returns to the moving
carrier, so the two sides of a typed equation transform by the same map.
These definitions are also the shared input of the context and translation APIs.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory MvPolynomial
open SHIGURE.SemanticChanges

/-- The corresponding retyping of an independent natural linear map. -/
def retypeLinear {R : Type u} [CommRing R] {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (F : NaturalLinearMap R m' n') : NaturalLinearMap R m n where
  run {S} _ _ :=
    { toFun := fun x i => F.run (fun j => x (Fin.cast hm.symm j)) (Fin.cast hn i)
      map_add' := by
        intro x y
        exact funext fun i => congrFun (map_add F.run
          (fun j => x (Fin.cast hm.symm j)) (fun j => y (Fin.cast hm.symm j))) (Fin.cast hn i)
      map_smul' := by
        intro a x
        exact funext fun i => congrFun (map_smul F.run a
          (fun j => x (Fin.cast hm.symm j))) (Fin.cast hn i) }
  natural g x := funext fun i =>
    congrFun (F.natural g (fun j => x (Fin.cast hm.symm j))) (Fin.cast hn i)

namespace DiagramSignature

/-- An extra fixed copy of each framed carrier is kept in the typed signature. -/
abbrev TypedSort (D : DiagramSignature) := Fin D.carrierCount ⊕ Fin D.fixedCount

/-- The edge declarations include each state edge and both fixed-identification maps. -/
abbrev TypedArrow (D : DiagramSignature) :=
  Fin D.edgeCount ⊕ (Fin D.fixedCount ⊕ Fin D.fixedCount)

/-- The finite numbering of typed sorts is used solely by the existing typed-term API. -/
def typedSortEquiv (D : DiagramSignature) : D.TypedSort ≃ Fin (Fintype.card D.TypedSort) :=
  Fintype.equivFin _

/-- The finite numbering of all state and fixed arrows. -/
def typedArrowEquiv (D : DiagramSignature) : D.TypedArrow ≃ Fin (Fintype.card D.TypedArrow) :=
  Fintype.equivFin _

/-- The original carrier as a typed sort. -/
def originalSort (D : DiagramSignature) (s : Fin D.carrierCount) : Fin (Fintype.card D.TypedSort) :=
  D.typedSortEquiv (.inl s)

/-- The external fixed copy of a framed carrier. -/
def externalSort (D : DiagramSignature) (a : Fin D.fixedCount) : Fin (Fintype.card D.TypedSort) :=
  D.typedSortEquiv (.inr a)

/-- The exact rank of a finite typed sort. -/
def typedRank (D : DiagramSignature) : Fin (Fintype.card D.TypedSort) → ℕ :=
  fun s => match D.typedSortEquiv.symm s with
  | .inl i => D.rank i
  | .inr a => D.rank (D.fixedCarrier a)

/-- Typed source of a state, frame, or inverse-frame declaration. -/
def typedSource (D : DiagramSignature) : D.TypedArrow → Fin (Fintype.card D.TypedSort)
  | .inl e => D.originalSort (D.source e)
  | .inr (.inl a) => D.originalSort (D.fixedCarrier a)
  | .inr (.inr a) => D.externalSort a

/-- Typed target; the frame's target is its external fixed copy. -/
def typedTarget (D : DiagramSignature) : D.TypedArrow → Fin (Fintype.card D.TypedSort)
  | .inl e => D.originalSort (D.target e)
  | .inr (.inl a) => D.externalSort a
  | .inr (.inr a) => D.originalSort (D.fixedCarrier a)

/-- The candidate signature as an existing typed polynomial-change shape.
All primitive maps keep their declared input occurrences and output. -/
def typedShape (D : DiagramSignature) : PolynomialChangeShape where
  sortCount := Fintype.card D.TypedSort
  rank := D.typedRank
  primitiveCount := D.primitiveCount
  primitiveArity f := ⟨D.arity f, (fun i => D.originalSort (D.input f i)), D.originalSort (D.output f)⟩
  degree := D.degree
  arrowCount := Fintype.card D.TypedArrow
  source e := D.typedSource (D.typedArrowEquiv.symm e)
  target e := D.typedTarget (D.typedArrowEquiv.symm e)
  fixedSort s := match D.typedSortEquiv.symm s with
    | .inl i => D.fixedSort i
    | .inr _ => True

/-- Original sorts keep their exact ranks. -/
theorem typedRank_original (D : DiagramSignature) (s : Fin D.carrierCount) :
    D.typedShape.rank (D.originalSort s) = D.rank s := by
  simp only [typedShape, typedRank, originalSort, Equiv.symm_apply_apply]

/-- Every external copy has the rank of its framed carrier. -/
theorem typedRank_external (D : DiagramSignature) (a : Fin D.fixedCount) :
    D.typedShape.rank (D.externalSort a) = D.rank (D.fixedCarrier a) := by
  simp only [typedShape, typedRank, externalSort, Equiv.symm_apply_apply]

/-- Primitive input coordinates are exactly the original coordinates, with only numbering changed. -/
def typedInputEquiv (D : DiagramSignature) (f : Fin D.primitiveCount) :
    D.InputCoordinate f ≃ D.typedShape.Input f :=
  Equiv.sigmaCongr (Equiv.refl _) (fun i => finCongr (D.typedRank_original (D.input f i)).symm)

/-- Numbering an arrow and reading its source recovers its actual typed source. -/
theorem typedSource_numbered (D : DiagramSignature) (e : D.TypedArrow) :
    D.typedShape.source (D.typedArrowEquiv e) = D.typedSource e := by
  change D.typedSource (D.typedArrowEquiv.symm (D.typedArrowEquiv e)) = D.typedSource e
  rw [Equiv.symm_apply_apply]

/-- Numbering an arrow and reading its target recovers its actual typed target. -/
theorem typedTarget_numbered (D : DiagramSignature) (e : D.TypedArrow) :
    D.typedShape.target (D.typedArrowEquiv e) = D.typedTarget e := by
  change D.typedTarget (D.typedArrowEquiv.symm (D.typedArrowEquiv e)) = D.typedTarget e
  rw [Equiv.symm_apply_apply]

/-- Dimension of the source of an actual numbered state edge. -/
def stateSourceRank (D : DiagramSignature) (e : Fin D.edgeCount) :
    D.typedShape.rank (D.typedShape.source (D.typedArrowEquiv (.inl e))) = D.rank (D.source e) :=
  (congrArg D.typedShape.rank (D.typedSource_numbered (.inl e))).trans (D.typedRank_original _)

/-- Dimension of the target of an actual numbered state edge. -/
def stateTargetRank (D : DiagramSignature) (e : Fin D.edgeCount) :
    D.typedShape.rank (D.typedShape.target (D.typedArrowEquiv (.inl e))) = D.rank (D.target e) :=
  (congrArg D.typedShape.rank (D.typedTarget_numbered (.inl e))).trans (D.typedRank_original _)

/-- Dimension of the source of the numbered forward fixed identification. -/
def fixedSourceRank (D : DiagramSignature) (a : Fin D.fixedCount) :
    D.typedShape.rank (D.typedShape.source (D.typedArrowEquiv (.inr (.inl a)))) =
      D.rank (D.fixedCarrier a) :=
  (congrArg D.typedShape.rank (D.typedSource_numbered (.inr (.inl a)))).trans (D.typedRank_original _)

/-- Dimension of the target of the numbered forward fixed identification. -/
def fixedTargetRank (D : DiagramSignature) (a : Fin D.fixedCount) :
    D.typedShape.rank (D.typedShape.target (D.typedArrowEquiv (.inr (.inl a)))) =
      D.rank (D.fixedCarrier a) :=
  (congrArg D.typedShape.rank (D.typedTarget_numbered (.inr (.inl a)))).trans (D.typedRank_external _)

/-- Dimension of the source of the numbered inverse fixed identification. -/
def inverseSourceRank (D : DiagramSignature) (a : Fin D.fixedCount) :
    D.typedShape.rank (D.typedShape.source (D.typedArrowEquiv (.inr (.inr a)))) =
      D.rank (D.fixedCarrier a) :=
  (congrArg D.typedShape.rank (D.typedSource_numbered (.inr (.inr a)))).trans (D.typedRank_external _)

/-- Dimension of the target of the numbered inverse fixed identification. -/
def inverseTargetRank (D : DiagramSignature) (a : Fin D.fixedCount) :
    D.typedShape.rank (D.typedShape.target (D.typedArrowEquiv (.inr (.inr a)))) =
      D.rank (D.fixedCarrier a) :=
  (congrArg D.typedShape.rank (D.typedTarget_numbered (.inr (.inr a)))).trans (D.typedRank_original _)

end DiagramSignature

variable {D E : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]


/-- Evaluate any typed state/fixed arrow directly in the independent semantic data. -/
def SemanticData.typedArrow (A : SemanticData D R) (e : D.TypedArrow) :
    NaturalLinearMap R (D.typedShape.rank (D.typedSource e))
      (D.typedShape.rank (D.typedTarget e)) :=
  match e with
  | .inl e => retypeLinear (D.typedRank_original (D.source e))
      (D.typedRank_original (D.target e)) (A.edge e)
  | .inr (.inl a) => retypeLinear (D.typedRank_original (D.fixedCarrier a))
      (D.typedRank_external a) (A.frame a)
  | .inr (.inr a) => retypeLinear (D.typedRank_external a)
      (D.typedRank_original (D.fixedCarrier a)) (A.frameInverse a)

/-- Independent evaluation of typed terms, using original natural primitives
and the actual natural state/fixed maps at each constructor. -/
def SemanticData.evalTyped (A : SemanticData D R) (c : k →+* R)
    {S : Type u} [CommRing S] [Algebra R S] {q : ℕ}
    {Γ : Fin q → Fin D.typedShape.sortCount}
    (x : ∀ i, Fin (D.typedShape.rank (Γ i)) → S) :
    ∀ {s}, D.typedShape.Term k Γ s → Fin (D.typedShape.rank s) → S
  | _, .variable i => x i
  | _, .primitive f args => fun j =>
      (A.primitive f (Fin.cast (D.typedRank_original (D.output f)) j)).run
        (fun i => A.evalTyped c x (args i.1)
          ((D.typedInputEquiv f) i).2)
  | _, .arrow e t => (A.typedArrow (D.typedArrowEquiv.symm e)).run (A.evalTyped c x t)
  | _, .zero _ => 0
  | _, .add a b => A.evalTyped c x a + A.evalTyped c x b
  | _, .smul a b => (algebraMap R S (c a)) • A.evalTyped c x b

/-- The dimension of an unnumbered typed sort is the original carrier's dimension. -/
private def DiagramSignature.typedRankAt (D : DiagramSignature) : D.TypedSort → ℕ
  | .inl s => D.rank s
  | .inr a => D.rank (D.fixedCarrier a)

/-- Numbering a typed sort and reading its rank recovers its unnumbered rank. -/
private theorem DiagramSignature.typedRank_numbered (D : DiagramSignature) (s : D.TypedSort) :
    D.typedShape.rank (D.typedSortEquiv s) = D.typedRankAt s := by
  change D.typedRankAt (D.typedSortEquiv.symm (D.typedSortEquiv s)) = D.typedRankAt s
  rw [Equiv.symm_apply_apply]

/-- Retyping a family of actions changes only the coordinate labels at an equal index. -/
private theorem retype_application {J : Type} (rank : J → ℕ) {S : Type u}
    (F : ∀ s, (Fin (rank s) → S) → (Fin (rank s) → S))
    {s t : J} (h : s = t) (hr : rank s = rank t) (x : Fin (rank s) → S) (i : Fin (rank s)) :
    F s x i = F t (fun j => x (Fin.cast hr.symm j)) (Fin.cast hr i) := by
  subst t
  rfl

namespace SemanticComparison

variable {A B : SemanticData E R} (f : SemanticComparison A B)
variable {S : Type u} [CommRing S] [Algebra R S]

/-- The two sorts of typed action are the original comparison and the external identity. -/
private def typedLinearAt (s : E.TypedSort) :
    (Fin (E.typedRankAt s) → S) →ₗ[S] (Fin (E.typedRankAt s) → S) :=
  match s with
  | .inl i => (f.onCarrier i).toLinearMap
  | .inr _ => LinearMap.id

/-- The comparison acts on every typed coordinate vector, including all external fixed copies. -/
def typedLinear (s : Fin E.typedShape.sortCount) :
    (Fin (E.typedShape.rank s) → S) →ₗ[S] (Fin (E.typedShape.rank s) → S) :=
  f.typedLinearAt (E.typedSortEquiv.symm s)

/-- Both the original comparison and the identity on an external fixed copy are injective. -/
theorem typedLinear_injective (s : Fin E.typedShape.sortCount) :
    Function.Injective (f.typedLinear (S := S) s) := by
  have injectiveAt (t : E.TypedSort) : Function.Injective (f.typedLinearAt (S := S) t) := by
    cases t with
    | inl i => exact (f.onCarrier (S := S) i).injective
    | inr _ => exact Function.injective_id
  exact injectiveAt (E.typedSortEquiv.symm s)

/-- Numbering a carrier leaves its comparison action unchanged after coordinate retyping. -/
private theorem typedLinear_numbered (s : E.TypedSort)
    (x : Fin (E.typedShape.rank (E.typedSortEquiv s)) → S)
    (i : Fin (E.typedShape.rank (E.typedSortEquiv s))) :
    f.typedLinear (E.typedSortEquiv s) x i =
      f.typedLinearAt s (fun j => x (Fin.cast (E.typedRank_numbered s).symm j))
        (Fin.cast (E.typedRank_numbered s) i) :=
  retype_application E.typedRankAt (fun j => ⇑(f.typedLinearAt j))
    (E.typedSortEquiv.symm_apply_apply s) (E.typedRank_numbered s) x i

/-- At an original carrier the typed linear comparison is the original comparison on its coordinates. -/
theorem typedLinear_original (s : Fin E.carrierCount)
    (x : Fin (E.typedShape.rank (E.originalSort s)) → S)
    (i : Fin (E.typedShape.rank (E.originalSort s))) :
    f.typedLinear (E.originalSort s) x i =
      f.onCarrier s (fun j => x (Fin.cast (E.typedRank_original s).symm j))
        (Fin.cast (E.typedRank_original s) i) :=
  f.typedLinear_numbered (.inl s) x i

/-- An external copy of a framed carrier has the identity comparison. -/
theorem typedLinear_external (a : Fin E.fixedCount)
    (x : Fin (E.typedShape.rank (E.externalSort a)) → S)
    (i : Fin (E.typedShape.rank (E.externalSort a))) :
    f.typedLinear (E.externalSort a) x i = x i := by
  exact f.typedLinear_numbered (.inr a) x i

/-- Every fixed sort in the typed presentation acts by the identity. -/
theorem typedLinear_fixed (s : Fin E.typedShape.sortCount) (hs : E.typedShape.fixedSort s) :
    f.typedLinear (S := S) s = LinearMap.id := by
  have fixed (t : E.TypedSort)
      (h : match t with | .inl j => E.fixedSort j | .inr _ => True) :
      f.typedLinearAt (S := S) t = LinearMap.id := by
    cases t with
    | inl j =>
      exact congrArg LinearEquiv.toLinearMap (f.fixedSort (S := S) j h)
    | inr _ => rfl
  exact fixed (E.typedSortEquiv.symm s) hs

end SemanticComparison

/-- The natural arrow action retypes both the input vector and its output coordinate. -/
theorem retypeLinear_apply {S : Type u} [CommRing S] [Algebra R S]
    {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (F : NaturalLinearMap R m' n')
    (x : Fin m → S) (i : Fin n) :
    (retypeLinear hm hn F).run x i =
      F.run (fun j => x (Fin.cast hm.symm j)) (Fin.cast hn i) := rfl

namespace SemanticComparison

variable {P : Presentation E k} {c : k →+* R} {A B : SemanticObject P c} (f : A ⟶ B)
variable {S : Type u} [CommRing S] [Algebra R S]

/-- A comparison preserving fixed trivializations also preserves their actual inverses. -/
private theorem frameInverse_comm (a : Fin E.fixedCount) (x : Fin (E.rank (E.fixedCarrier a)) → S) :
    f.onCarrier (E.fixedCarrier a) ((A.val.frameInverse a).run x) =
      (B.val.frameInverse a).run x := by
  have h := (f.frame a ((A.val.frameInverse a).run x)).trans (A.property.2.2.1 S a x).1
  exact ((B.property.2.2.1 S a _).2).symm.trans (congrArg (B.val.frameInverse a).run h)

/-- Each actual typed arrow commutes with the comparison on its two sorts. -/
private theorem typedArrow_comm (e : Fin E.typedShape.arrowCount) :
    ∀ x : Fin (E.typedShape.rank (E.typedShape.source e)) → S,
      f.typedLinear (E.typedShape.target e) ((A.val.typedArrow (E.typedArrowEquiv.symm e)).run x) =
        (B.val.typedArrow (E.typedArrowEquiv.symm e)).run
          (f.typedLinear (E.typedShape.source e) x) := by
  change ∀ x : Fin (E.typedShape.rank (E.typedSource (E.typedArrowEquiv.symm e))) → S,
    f.typedLinear (E.typedTarget (E.typedArrowEquiv.symm e))
        ((A.val.typedArrow (E.typedArrowEquiv.symm e)).run x) =
      (B.val.typedArrow (E.typedArrowEquiv.symm e)).run
        (f.typedLinear (E.typedSource (E.typedArrowEquiv.symm e)) x)
  generalize E.typedArrowEquiv.symm e = z
  rcases z with e | (a | a)
  · intro x
    funext i
    simp only [DiagramSignature.typedSource, DiagramSignature.typedTarget, SemanticData.typedArrow,
      retypeLinear_apply, typedLinear_original]
    exact congrFun (f.edge e _) (Fin.cast (E.typedRank_original (E.target e)) i)
  · intro x
    funext i
    simp only [DiagramSignature.typedSource, DiagramSignature.typedTarget, SemanticData.typedArrow,
      retypeLinear_apply, typedLinear_original, typedLinear_external]
    exact (congrFun (f.frame a _) (Fin.cast (E.typedRank_external a) i)).symm
  · intro x
    funext i
    simp only [DiagramSignature.typedSource, DiagramSignature.typedTarget, SemanticData.typedArrow,
      retypeLinear_apply, typedLinear_original, typedLinear_external]
    exact congrFun (frameInverse_comm f a _) (Fin.cast (E.typedRank_original (E.fixedCarrier a)) i)

/-- Applying the comparison after evaluating a typed term equals evaluating it on the compared tuple. -/
theorem evalTyped_comm {q : ℕ} {Γ : Fin q → Fin E.typedShape.sortCount}
    (x : ∀ i, Fin (E.typedShape.rank (Γ i)) → S) {s} (t : E.typedShape.Term k Γ s) :
    f.typedLinear s (A.val.evalTyped c x t) =
      B.val.evalTyped c (fun i => f.typedLinear (Γ i) (x i)) t := by
  induction t with
  | «variable» i => rfl
  | primitive p args ih =>
    let y : E.InputCoordinate p → S :=
      fun j => A.val.evalTyped c x (args j.1) ((E.typedInputEquiv p) j).2
    let x' := fun i => f.typedLinear (Γ i) (x i)
    have hy (j : E.InputCoordinate p) :
        B.val.evalTyped c x' (args j.1) ((E.typedInputEquiv p) j).2 =
          f.onCarrier (E.input p j.1) (fun w => y ⟨j.1, w⟩) j.2 := by
      change B.val.evalTyped c (fun i => f.typedLinear (Γ i) (x i)) (args j.1)
        ((E.typedInputEquiv p) j).2 = _
      rw [← ih j.1]
      change f.typedLinear (E.originalSort (E.input p j.1)) (A.val.evalTyped c x (args j.1))
        (Fin.cast (E.typedRank_original (E.input p j.1)).symm j.2) = _
      exact f.typedLinear_original (E.input p j.1) (A.val.evalTyped c x (args j.1)) _
    funext j
    change f.typedLinear (E.originalSort (E.output p)) (fun i =>
        (A.val.primitive p (Fin.cast (E.typedRank_original (E.output p)) i)).run y) j =
      (B.val.primitive p (Fin.cast (E.typedRank_original (E.output p)) j)).run
        (fun i => B.val.evalTyped c x' (args i.1) ((E.typedInputEquiv p) i).2)
    rw [f.typedLinear_original]
    simp only [hy]
    exact congrFun (f.primitive p y) (Fin.cast (E.typedRank_original (E.output p)) j)
  | arrow e t ih =>
    change f.typedLinear _ ((A.val.typedArrow (E.typedArrowEquiv.symm e)).run
        (A.val.evalTyped c x t)) =
      (B.val.typedArrow (E.typedArrowEquiv.symm e)).run
        (B.val.evalTyped c (fun i => f.typedLinear (Γ i) (x i)) t)
    exact (typedArrow_comm f e (A.val.evalTyped c x t)).trans
      (congrArg (B.val.typedArrow (E.typedArrowEquiv.symm e)).run ih)
  | zero s => simp only [SemanticData.evalTyped, map_zero]
  | add a b ha hb => simp only [SemanticData.evalTyped, map_add, ha, hb]
  | smul a t ht => simp only [SemanticData.evalTyped, map_smul, ht]

end SemanticComparison

end SHIGURE.ConstrainedChanges.PolynomialCandidates
