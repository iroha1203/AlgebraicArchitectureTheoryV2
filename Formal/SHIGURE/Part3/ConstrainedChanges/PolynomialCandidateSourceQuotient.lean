import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceTotalWords
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourcePathValues

/-! # Descend the same candidate to the original indexing category of named models -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (c : k →+* R) (A : SemanticObject I.generator.presentation c)

/-- The genuine named theory arrow changes vector sorts exactly as the
original word. -/
theorem wordSort {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.SortAt a) :
    (I.wordInterpretation p).onSort (V.vectorSort a s) = V.vectorSort b (p.onSort s) := by
  induction p with
  | nil => rfl
  | snoc g p ih => exact congrArg (partISortMap g) ih

private theorem wordCoefficientSort {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordInterpretation p).onSort none = none := by
  induction p with
  | nil => rfl
  | snoc g p ih => exact congrArg (partISortMap g) ih

private theorem state_cast_heq (g : Fin V.generatorCount) {s t : V.PartISort (V.source g)}
    (same : s = t) {x : V.partICarrier (V.source g) T s} {y : V.partICarrier (V.source g) T t}
    (equal : HEq x y) : HEq (partIState g A.val s x) (partIState g A.val t y) := by
  cases same
  rw [eq_of_heq equal]

/-- The original full model map evaluates by the written composite of
candidate matrices. The heterogeneous equality records only the sort name
transport along the original word. -/
theorem wordCarrierMap_heq_run {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.SortAt a)
    (x : Fin (V.rank s.val) → T) :
    HEq (I.wordCarrierMap c A p (V.vectorSort a s) x) (p.run A.val s x) := by
  induction p with
  | nil => rfl
  | snoc g p ih => exact I.state_cast_heq c A g (I.wordSort p s) ih

private def forgetNumbering {v : Fin V.vertexCount} (x : VertexStates (V := V) T v) :
    Σ s : V.SortAt v, Fin (V.rank s.val) → T :=
  ⟨x.1, fun j => x.2 (Fin.cast (V.signature.typedRank_original x.1.val).symm j)⟩

omit [CommRing T] in
private theorem forgetNumbering_number {v : Fin V.vertexCount} (s : V.SortAt v)
    (x : Fin (V.rank s.val) → T) :
    forgetNumbering (⟨s, numberCarrier (D := V.signature) (T := T) s.val x⟩ : VertexStates (V := V) T v) = ⟨s,x⟩ := by
  congr 1

private theorem relationMatrices (i : Fin S.geometry.relationCount)
    (s : V.SortAt (S.geometry.relation i).source) (x : Fin (V.rank s.val) → T) :
    HEq ((S.geometry.relation i).lhs.run A.val s x) ((S.geometry.relation i).rhs.run A.val s x) := by
  let B := S.coordinateDisplay.baseCandidate c (S.coordinateCandidate c (I.generator.lawCandidate c A))
  let r := S.geometry.relation i
  have arrows := S.coordinateDisplay.base.statePaths_respect c B T
    (IndexRel.written (relations := S.coordinateDisplay.base.relation) i)
  have states := congrArg (fun f : VertexStates (V := V) T r.source ⟶ VertexStates (V := V) T r.target =>
    f ⟨s, numberCarrier (D := V.signature) (T := T) s.val x⟩) arrows
  change (Paths.lift (stateEdges A.val T)).map r.lhs.indexPath ⟨s, numberCarrier (D := V.signature) (T := T) s.val x⟩ =
    (Paths.lift (stateEdges A.val T)).map r.rhs.indexPath ⟨s, numberCarrier (D := V.signature) (T := T) s.val x⟩ at states
  rw [statePath_apply, statePath_apply, word_run_sortPath, word_run_sortPath] at states
  have words := congrArg forgetNumbering states
  rw [forgetNumbering_number, forgetNumbering_number] at words
  exact (Sigma.mk.inj_iff.mp words).2

/-- The written relations hold in the actual total category. Their theory
part is the original mutual derivations; their state part comes from the
same candidate's original expanded relation rows. -/
theorem totalEdges_respect {a b : Paths (IndexVertex V)} {p q : a ⟶ b}
    (rel : IndexRel S.geometry.relation p q) :
    (Paths.lift (I.totalEdges c A T)).map p = (Paths.lift (I.totalEdges c A T)).map q := by
  cases rel with
  | written i =>
    rw [I.totalEdges_map_word, I.totalEdges_map_word]
    let r := S.geometry.relation i
    apply totalHom_ext_state
    · exact (SHIGURE.Theory.ofInterpretation_eq_iff _ _).mpr (I.theoryRelations i)
    · intro s x
      change HEq ((I.wordStructureMap c A r.lhs).onSort s x) ((I.wordStructureMap c A r.rhs).onSort s x)
      rw [I.wordStructureMap_onSort, I.wordStructureMap_onSort]
      cases s with
      | none =>
        have constant {b : Fin V.vertexCount} (w : V.Word r.source b) :
            HEq (I.wordCarrierMap c A w (T := T) none (show T from x)) (show T from x) := by
          induction w with
          | nil => rfl
          | snoc g w ih => exact I.state_cast_heq c A (T := T) g (I.wordCoefficientSort w) ih
        exact (constant r.lhs).trans (constant r.rhs).symm
      | some s =>
        exact (I.wordCarrierMap_heq_run c A r.lhs s.down x).trans
          ((I.relationMatrices c A i s.down x).trans (I.wordCarrierMap_heq_run c A r.rhs s.down x).symm)

/-- Each actual rule candidate gives an original indexing diagram valued in
the total category of genuine named models, with its full original state
morphisms. -/
def actualIndexDiagram (x : SyntaxGroupoid (PolynomialRules.presentation I.generator.presentation c))
    (T : Type u) [CommRing T] [Algebra R T] : IndexCategory S.geometry.relation ⥤ TotalModel.{u} :=
  let A := (PolynomialRules.actualEvaluation I.generator.presentation c).obj x
  CategoryTheory.Quotient.lift (IndexRel S.geometry.relation) (Paths.lift (I.totalEdges c A T))
    (fun _ _ _ _ rel => I.totalEdges_respect c A (T := T) rel)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
