import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceWords
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalDiagram

/-! # The old expanded relation rows act by the original word matrices -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE CategoryTheory

variable {D : DiagramSignature} {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

private def reindexPath {a b a' b' : Vertex D} (source : a = a') (target : b = b')
    (p : Quiver.Path a b) : Quiver.Path a' b' :=
  cast (congrArg₂ Quiver.Path source target) p

private theorem reindexPath_run (A : SemanticData D R)
    {a b a' b' : Vertex D} (source : a = a') (target : b = b')
    (p : Quiver.Path a b) (x : Fin (D.typedShape.rank a'.sort) → T) :
    (Paths.lift (arrowModel A T)).map (reindexPath source target p) x =
      cast (congrArg (fun v : Vertex D => Fin (D.typedShape.rank v.sort) → T) target)
        ((Paths.lift (arrowModel A T)).map p
          (cast (congrArg (fun v : Vertex D => Fin (D.typedShape.rank v.sort) → T) source.symm) x)) := by
  cases source
  cases target
  rfl

omit [CommRing T] in
private theorem cast_vector {m n : ℕ} (same : m = n) (x : Fin m → T) (j : Fin n) :
    cast (congrArg (fun d => Fin d → T) same) x j = x (Fin.cast same.symm j) := by
  cases same
  rfl

private def componentPath {s t : Fin D.carrierCount} (e : ComponentAt D s t) :
    Quiver.Path (⟨D.originalSort s⟩ : Vertex D) ⟨D.originalSort t⟩ :=
  reindexPath
    (congrArg Vertex.mk (by rw [DiagramSignature.typedSource_numbered, DiagramSignature.typedSource, e.source]))
    (congrArg Vertex.mk (by rw [DiagramSignature.typedTarget_numbered, DiagramSignature.typedTarget, e.target]))
    (Quiver.Hom.toPath (V := Vertex D) (Edge.named (D := D) (D.typedArrowEquiv (.inl e.edge))))

/-- Number a vector at a sort of the original all-algebra state model. -/
def numberCarrier (s : Fin D.carrierCount) (x : Fin (D.rank s) → T) :
    Fin (D.typedShape.rank (D.originalSort s)) → T :=
  fun i => x (Fin.cast (D.typedRank_original s) i)

private theorem typedArrow_state_run (A : SemanticData D R) {e : Fin D.edgeCount}
    {d : D.TypedArrow} (same : d = .inl e)
    (x : Fin (D.typedShape.rank (D.typedSource d)) → T)
    (j : Fin (D.typedShape.rank (D.typedTarget d))) :
    (A.typedArrow d).run x j =
      (A.edge e).run
        (fun i => x (Fin.cast ((congrArg (fun d => D.typedShape.rank (D.typedSource d)) same).trans
          (D.typedRank_original (D.source e))).symm i))
        (Fin.cast ((congrArg (fun d => D.typedShape.rank (D.typedTarget d)) same).trans
          (D.typedRank_original (D.target e))) j) := by
  subst d
  exact retypeLinear_apply (D.typedRank_original (D.source e))
    (D.typedRank_original (D.target e)) (A.edge e) x j

private theorem componentPath_run {s t : Fin D.carrierCount} (e : ComponentAt D s t)
    (A : SemanticData D R) (x : Fin (D.rank s) → T) :
    (Paths.lift (arrowModel A T)).map (componentPath e) (numberCarrier s x) =
      numberCarrier t ((e.natural A).run x) := by
  obtain ⟨e, rfl, rfl⟩ := e
  unfold componentPath
  rw [reindexPath_run]
  funext j
  rw [cast_vector]
  have raw_step :
      (Paths.lift (arrowModel A T)).map
        (Quiver.Hom.toPath (V := Vertex D) (Edge.named (D := D) (D.typedArrowEquiv (.inl e)))) =
      (arrowModel A T).map (Edge.named (D := D) (D.typedArrowEquiv (.inl e))) := by
    simp only [Quiver.Hom.toPath, Paths.lift_cons, Paths.lift_nil]
    exact Category.id_comp _
  rw [raw_step]
  change (A.typedArrow (D.typedArrowEquiv.symm (D.typedArrowEquiv (.inl e)))).run _ _ = _
  rw [typedArrow_state_run A (D.typedArrowEquiv.symm_apply_apply (.inl e))]
  have hs : D.typedShape.rank (D.originalSort (D.source e)) =
      D.typedShape.rank (D.typedShape.source (D.typedArrowEquiv (.inl e))) := by
    rw [DiagramSignature.typedSource_numbered]
    rfl
  have inputs :
      (fun i : Fin (D.rank (D.source e)) =>
        (cast (congrArg (fun n => Fin n → T) hs) (numberCarrier (D.source e) x))
          (Fin.cast (hs.symm.trans (D.typedRank_original (D.source e))).symm i)) = x := by
    funext i
    rw [cast_vector]
    apply congrArg x
    apply Fin.ext
    rfl
    all_goals exact hs
  have applied := congrArg ((A.edge e).run (S := T)) inputs
  apply (congrFun applied _).trans
  exact congrArg ((A.edge e).run x) (Fin.ext rfl)
  all_goals
    rw [DiagramSignature.typedTarget_numbered]
    rfl

variable {V : VertexSignatures}

private theorem componentPath_is_statePath (g : Fin V.generatorCount) (s : V.SortAt (V.source g)) :
    componentPath (V.component g s) = V.statePath g s := by
  unfold componentPath VertexSignatures.statePath reindexPath VertexSignatures.component
  rfl

/-- The state matrices in the actual original word agree with evaluation of
the already generated expanded relation path at the same numbered inputs. -/
theorem word_run_sortPath (A : SemanticData V.signature R) {a b : Fin V.vertexCount}
    (p : V.Word a b) (s : V.SortAt a) (x : Fin (V.rank s.val) → T) :
    (Paths.lift (arrowModel A T)).map (p.sortPath s) (numberCarrier (D := V.signature) (T := T) s.val x) =
      numberCarrier (D := V.signature) (T := T) (p.onSort s).val (p.run A s x) := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    change (Paths.lift (arrowModel A T)).map (p.sortPath s ≫ V.statePath g (p.onSort s))
      (numberCarrier (D := V.signature) (T := T) s.val x) = _
    rw [Functor.map_comp]
    change (Paths.lift (arrowModel A T)).map (V.statePath g (p.onSort s))
      ((Paths.lift (arrowModel A T)).map (p.sortPath s) (numberCarrier (D := V.signature) (T := T) s.val x)) = _
    rw [ih, ← componentPath_is_statePath]
    exact componentPath_run (V.component g (p.onSort s)) A (p.run A s x)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
