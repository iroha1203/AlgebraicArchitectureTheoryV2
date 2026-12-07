import Formal.SHIGURE.Part1.TheorySortMaps
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramContextTerminals
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramMatrixComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms
import Formal.SHIGURE.Part3.ConstrainedChanges.RuleExpressionSubstitution
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport

universe u


/-! # Full matrices of an original theory-changing native endpoint

The endpoint keeps its original theory isomorphism. A supplied original rank
equality normalizes only its state model, and primitive preservation is read
on every coefficient algebra. Both full native families are recovered.
-/

noncomputable section

open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Rank normalization is a full equivalence on the actual native model
isomorphisms, using the given rank equality before matrix extraction. -/
def nativeAtRankIsoEquiv {A B : NaturalModels R T} (same : B.1 = A.1) :
    (A ≅ B) ≃ NaturalLinearModelIso A.2 (modelAtRank B A.1 same) where
  toFun := isoAtRank same
  invFun a := naturalModelCategoryIso a ≪≫ eqToIso (modelAtRank_sigma B A.1 same)
  left_inv e := by
    let n : (⟨A.1, modelAtRank B A.1 same⟩ : NaturalModels R T) ≅ B :=
      eqToIso (modelAtRank_sigma B A.1 same)
    change naturalModelCategoryIso (naturalModelCategoryIsoInverse (e ≪≫ n.symm)) ≪≫ n = e
    have recovered :
        naturalModelCategoryIso (naturalModelCategoryIsoInverse (e ≪≫ n.symm)) = e ≪≫ n.symm :=
      naturalModelCategoryIsoEquiv.right_inv (e ≪≫ n.symm)
    exact (congrArg (fun a => a ≪≫ n) recovered).trans (by
      rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl])
  right_inv a := by
    let n : (⟨A.1, modelAtRank B A.1 same⟩ : NaturalModels R T) ≅ B :=
      eqToIso (modelAtRank_sigma B A.1 same)
    change naturalModelCategoryIsoInverse ((naturalModelCategoryIso a ≪≫ n) ≪≫ n.symm) = a
    rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    exact naturalModelCategoryIsoEquiv.left_inv a

variable {rank : T.signature.SortType → ℕ} (A B : NaturalModel R T rank)

/-- All full basis matrices satisfying the original primitive equations.
The data is the GL family, rather than a completed native isomorphism. -/
structure ModelBasisComparison where
  matrices : PolynomialBasisFamily R rank
  total_comm (K : Type u) [CommRing K] [Algebra R K] (f : T.signature.Total)
      (xs : Assignment (fun s => Fin (rank s) → K) (T.signature.totalArity f).inputs) :
    matrices.natural.app K _ ((A.evaluate K).obj.total f xs) =
      (B.evaluate K).obj.total f (xs.map (matrices.natural.app K))
  quantity_comm (K : Type u) [CommRing K] [Algebra R K] (q : T.signature.Quantity)
      (xs : Assignment (fun s => Fin (rank s) → K) (T.signature.quantityArity q).inputs) :
    matrices.natural.app K _ ((A.evaluate K).obj.quantity q xs) =
      (B.evaluate K).obj.quantity q (xs.map (matrices.natural.app K))

namespace ModelBasisComparison

variable {A B}

/-- The original full matrix family determines the complete matrix comparison. -/
@[ext] theorem ext {a b : ModelBasisComparison A B} (h : a.matrices = b.matrices) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Every preserving matrix family extends to its independent native maps
and their original inverse family on all algebras. -/
def toNative (a : ModelBasisComparison A B) : NaturalLinearModelIso A B where
  toNaturalLinearStateIso := a.matrices.toNaturalIso
  total_comm := a.total_comm
  quantity_comm := a.quantity_comm

/-- Generic extraction reads every original matrix entry from the native map. -/
def ofNative (a : NaturalLinearModelIso A B) : ModelBasisComparison A B where
  matrices := a.toNaturalLinearStateIso.toBasisFamily
  total_comm K _ _ f xs := by
    rw [a.toNaturalLinearStateIso.toBasisFamily_natural]
    exact a.total_comm K f xs
  quantity_comm K _ _ q xs := by
    rw [a.toNaturalLinearStateIso.toBasisFamily_natural]
    exact a.quantity_comm K q xs

/-- Matrix extraction and extension recover both native families. -/
@[simp] theorem toNative_ofNative (a : NaturalLinearModelIso A B) :
    (ofNative a).toNative = a := by
  apply NaturalLinearModelIso.ext
  · exact a.toNaturalLinearStateIso.toBasisFamily_natural
  · exact a.toNaturalLinearStateIso.toBasisFamily_inv_natural

/-- Extension followed by extraction recovers every full GL entry. -/
@[simp] theorem ofNative_toNative (a : ModelBasisComparison A B) :
    ofNative a.toNative = a := by
  apply ext
  exact PolynomialBasisFamily.toNaturalIso_toBasisFamily a.matrices

end ModelBasisComparison

/-- Primitive-preserving full GL families classify every independent
native model isomorphism, before adding any diagram comparison. -/
def naturalModelBasisEquiv : NaturalLinearModelIso A B ≃ ModelBasisComparison A B where
  toFun := ModelBasisComparison.ofNative
  invFun := ModelBasisComparison.toNative
  left_inv := ModelBasisComparison.toNative_ofNative
  right_inv := ModelBasisComparison.ofNative_toNative

variable {X Y : TotalCategory (polynomialTotalSemantics R)}

/-- For an arbitrary original quotient theory isomorphism, all preserving
state isomorphisms correspond to full GL families at its supplied rank equality. -/
def polynomialEndpointStateMatrixEquiv (α : X.base ≅ Y.base)
    (same : (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber).1 =
      X.fiber.1) :
    (X.fiber ≅ ((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber) ≃
      ModelBasisComparison X.fiber.2
        (modelAtRank (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber)
          X.fiber.1 same) :=
  (nativeAtRankIsoEquiv same).trans (naturalModelBasisEquiv _ _)

/-- The endpoint correspondence extracts the same original full matrices
as the established theory-changing endpoint readout. -/
theorem polynomialEndpointStateMatrixEquiv_matrices
    (d : TotalEndpointIso (polynomialTotalSemantics R) X Y)
    (same : (((polynomialTotalSemantics R).map d.theoryIso.hom.op.toLoc).toFunctor.obj
      Y.fiber).1 = X.fiber.1) :
    ((polynomialEndpointStateMatrixEquiv d.theoryIso same) d.stateIso).matrices =
      polynomialEndpointMatrices d same := rfl

/-- Both state maps of the original endpoint return after full GL extraction. -/
theorem polynomialEndpointStateMatrixEquiv_recovery
    (d : TotalEndpointIso (polynomialTotalSemantics R) X Y)
    (same : (((polynomialTotalSemantics R).map d.theoryIso.hom.op.toLoc).toFunctor.obj
      Y.fiber).1 = X.fiber.1) :
    (polynomialEndpointStateMatrixEquiv d.theoryIso same).symm
      ((polynomialEndpointStateMatrixEquiv d.theoryIso same) d.stateIso) = d.stateIso :=
  (polynomialEndpointStateMatrixEquiv d.theoryIso same).symm_apply_apply d.stateIso

/-- Every preserving GL comparison returns after native extension, not only
the matrices arising from a preselected original endpoint. -/
theorem polynomialEndpointStateMatrixEquiv_matrix_recovery (α : X.base ≅ Y.base)
    (same : (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber).1 =
      X.fiber.1)
    (G : ModelBasisComparison X.fiber.2
      (modelAtRank (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber)
        X.fiber.1 same)) :
    (polynomialEndpointStateMatrixEquiv α same)
      ((polynomialEndpointStateMatrixEquiv α same).symm G) = G :=
  (polynomialEndpointStateMatrixEquiv α same).apply_symm_apply G

end SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices



/-! # Original sort-labelled state points of the polynomial total category

The point map forgets primitive preservation but retains the actual quotient
sort map and the entire original state vector. This gives the composition
readout used by shared, fixed and parameter conditions of indexed diagrams.
-/

noncomputable section
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R]

/-- The owning quotient pullback reads its original sort-indexed rank family. -/
theorem pullback_rank {T U : PolynomialTheory.{u}} (f : T ⟶ U)
    (B : NaturalModels R U.obj) :
    (((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj B).1 =
      B.1 ∘ Theory.sortMap f.hom := by
  change ((PolynomialTheory.modelPullback f).obj B).1 = B.1 ∘ Theory.sortMap f.hom
  exact Quotient.inductionOn
    (motive := fun q : T.obj ⟶ U.obj =>
      ((PolynomialTheory.modelPullback (R := R) (ObjectProperty.homMk q : T ⟶ U)).obj B).1 =
        B.1 ∘ Theory.sortMap q)
    f.hom (fun _ => rfl)

variable (K : Type u) [CommRing K] [Algebra R K]

/-- A whole original state vector together with its actual sort label. -/
abbrev Points (X : TotalCategory (polynomialTotalSemantics R)) :=
  Σ s : X.base.obj.signature.SortType, Fin (X.fiber.1 s) → K

/-- Read the same native total arrow, retaining its original translated sort. -/
def map {X Y : TotalCategory (polynomialTotalSemantics R)} (f : X ⟶ Y) : Points K X → Points K Y
  | ⟨s, x⟩ => ⟨Theory.sortMap f.base.hom s,
      cast (congrArg (fun n => Fin n → K) (congrFun (pullback_rank f.base Y.fiber) s))
        (f.fiber.val.app K s x)⟩

/-- A raw representative reads its literal original state map, without a new map choice. -/
theorem map_representative {T U : PolynomialTheory.{u}}
    (A : NaturalModels R T.obj) (B : NaturalModels R U.obj)
    (i : Interpretation T.obj U.obj) (a : A ⟶ (interpretationPullbackFunctor i).obj B)
    (s : T.obj.signature.SortType) (x : Fin (A.1 s) → K) :
    map K (X := ⟨T, A⟩) (Y := ⟨U, B⟩)
      ⟨ObjectProperty.homMk (Theory.ofInterpretation i), a⟩ ⟨s, x⟩ =
      ⟨i.onSort s, a.val.app K s x⟩ := rfl

/-- The original total state identity is the owning native rank transport. -/
theorem state_id (X : TotalCategory (polynomialTotalSemantics R)) :
    (𝟙 X : X ⟶ X).fiber =
      eqToHom ((congrArg (fun G : NaturalModels R X.base.obj ⥤ NaturalModels R X.base.obj =>
        G.obj X.fiber) (PolynomialTheory.modelPullback_id X.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber]
  simp only [Functor.toPseudoFunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]

/-- The original total composite keeps the actual quotient pullback compositor. -/
theorem state_comp {X Y Z : TotalCategory (polynomialTotalSemantics R)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).fiber = f.fiber ≫ (PolynomialTheory.modelPullback f.base).map g.fiber ≫
      eqToHom ((congrArg (fun G : NaturalModels R Z.base.obj ⥤ NaturalModels R X.base.obj =>
        G.obj Z.fiber) (PolynomialTheory.modelPullback_comp f.base g.base)).symm) := by
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
  rfl

/-- Composition in the actual stored polynomial row reads the original
two native maps, with the owning row category structure explicit. -/
theorem row_comp_apply (T : PolynomialTheory.{u})
    {A B C : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩}
    (f : A ⟶ B) (g : B ⟶ C) (s : T.obj.signature.SortType)
    (x : Fin (A.1 s) → K) :
    (@CategoryStruct.comp ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B C f g).val.app K s x =
      g.val.app K s (f.val.app K s x) := rfl

/-- The actual stored row equality arrow reads only its original rank cast. -/
theorem row_eqToHom_apply (T : PolynomialTheory.{u})
    {A B : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩} (same : A = B)
    (s : T.obj.signature.SortType) (x : Fin (A.1 s) → K) :
    (@eqToHom ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩)
      ((polynomialTotalSemantics R).obj ⟨Opposite.op T⟩).str.toCategoryStruct A B same).val.app K s x =
      cast (congrArg (fun M : (polynomialTotalSemantics R).obj ⟨Opposite.op T⟩ =>
        Fin (M.1 s) → K) same) x := by
  cases same
  rfl

/-- Identity acts identically on the same original labelled state vectors. -/
theorem map_id (X : TotalCategory (polynomialTotalSemantics R)) :
    map K (𝟙 X) = id := by
  funext ⟨s, x⟩
  change (⟨s, _⟩ : Points K X) = ⟨s, x⟩
  apply congrArg (fun x : Fin (X.fiber.1 s) → K => (⟨s, x⟩ : Points K X))
  rw [state_id]
  rw [NaturalModels.eqToHom_apply]
  rfl

/-- The original total composition acts by composition of the complete
sort-labelled state functions, including all quotient sort maps. -/
theorem map_comp {X Y Z : TotalCategory (polynomialTotalSemantics R)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    map K (f ≫ g) = map K g ∘ map K f := by
  rcases X with ⟨T, A⟩
  rcases Y with ⟨U, B⟩
  rcases Z with ⟨V, C⟩
  rcases f with ⟨⟨a⟩, f⟩
  rcases g with ⟨⟨b⟩, g⟩
  revert f g
  refine Quotient.inductionOn₂ a b ?_
  intro i j f g
  funext ⟨s, x⟩
  simp only [Function.comp_apply, map]
  rw [state_comp]
  refine Sigma.ext ?_ ?_
  · exact congrFun (Theory.sortMap_comp (Theory.ofInterpretation i) (Theory.ofInterpretation j)) s
  · apply heq_of_eq
    simp only [row_comp_apply (R := R) K T, row_eqToHom_apply (R := R) K T, cast_eq]
    rfl

/-- Whole native state points form an actual functor, so marking equations
compose and invert using the original total-category operations. -/
def functor : TotalCategory (polynomialTotalSemantics R) ⥤ Type u where
  obj := Points K
  map := map K
  map_id := map_id K
  map_comp := map_comp K

end SHIGURE.ConstrainedChanges.PolynomialIndexedPoints

universe w

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  (Q : FiniteDiagramPresentation.{u})

/-- The original theory indices and original generator theory squares.
Only quotient theory maps occur here; no state comparison is supplied. -/
structure TheoryIndex where
  theory : Q.Vertex → I ⥤ PolynomialTheory.{u}
  edgeTheory (e : Q.Edge) : theory e.1 ⟶ theory e.2.1

variable {Q} (T : TheoryIndex (I := I) Q) (O : I → Type w)
  (models : (i : I) → O i → (v : Q.Vertex) → NaturalModels R ((T.theory v).obj i).obj)

/-- The actual original vertex in the owning polynomial total category. -/
def vertex (i : I) (D : O i) (v : Q.Vertex) : TotalCategory (polynomialTotalSemantics R) :=
  ⟨(T.theory v).obj i, models i D v⟩

/-- Original labelled state vectors used by one of the simultaneous
shared-source, shared-target, fixed, or parameter conditions. Labels include
their original full vector arguments and change along the specified index;
their ranks and symbol names need not be constant across indices. -/
structure StatePins where
  labels (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex) : I ⥤ Type u
  point (i : I) (D : O i) (K : Type u) [CommRing K] [Algebra R K]
    (v : Q.Vertex) : (labels K v).obj i →
      PolynomialIndexedPoints.Points K (vertex T O models i D v)

/-- An actual graph of independent original models and original state maps,
with their original four families of marked state vectors. -/
structure NativeData where
  model : (i : I) → O i → (v : Q.Vertex) → NaturalModels R ((T.theory v).obj i).obj
  edge (i : I) (D : O i) (e : Q.Edge) :
    vertex T O model i D e.1 ⟶ vertex T O model i D e.2.1
  edge_base (i : I) (D : O i) (e : Q.Edge) :
    (edge i D e).base = (T.edgeTheory e).app i
  sharedSource : StatePins T O model
  sharedTarget : StatePins T O model
  fixed : StatePins T O model
  parameter : StatePins T O model

variable {O} (N : NativeData (R := R) T O)

/-- The independent original objects retain their specified index. -/
abbrev Object := Σ i, O i

/-- One original native vertex isomorphism is shared by every occurrence of
that vertex, with the specified index arrow retained as data. -/
structure Comparison (D E : Object (O := O)) where
  index : D.1 ⟶ E.1
  vertexIso (v : Q.Vertex) :
    vertex T O N.model D.1 D.2 v ≅ vertex T O N.model E.1 E.2 v
  vertex_base (v : Q.Vertex) :
    (vertexIso v).hom.base = (T.theory v).map index
  square (e : Q.Edge) :
    (vertexIso e.1).hom ≫ N.edge E.1 E.2 e = N.edge D.1 D.2 e ≫ (vertexIso e.2.1).hom
  shared_source (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.sharedSource.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (vertexIso v).hom
      (N.sharedSource.point D.1 D.2 K v p) =
        N.sharedSource.point E.1 E.2 K v ((N.sharedSource.labels K v).map index p)
  shared_target (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.sharedTarget.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (vertexIso v).hom
      (N.sharedTarget.point D.1 D.2 K v p) =
        N.sharedTarget.point E.1 E.2 K v ((N.sharedTarget.labels K v).map index p)
  fixed (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.fixed.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (vertexIso v).hom
      (N.fixed.point D.1 D.2 K v p) =
        N.fixed.point E.1 E.2 K v ((N.fixed.labels K v).map index p)
  parameter (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.parameter.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (vertexIso v).hom
      (N.parameter.point D.1 D.2 K v p) =
        N.parameter.point E.1 E.2 K v ((N.parameter.labels K v).map index p)

namespace Comparison

variable {T N} {D E F G : Object (O := O)}

/-- The original index arrow and full native vertex isomorphisms determine
the comparison. Only the original equality proofs are forgotten. -/
@[ext] theorem ext {a b : Comparison T N D E}
    (hi : a.index = b.index) (hv : a.vertexIso = b.vertexIso) : a = b := by
  cases a
  cases b
  cases hi
  cases hv
  rfl

/-- The original theory isomorphism, including its inverse, is retained. -/
theorem vertex_base_iso (a : Comparison T N D E) (v : Q.Vertex) :
    (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso (a.vertexIso v) =
      (T.theory v).mapIso (asIso a.index) :=
  Iso.ext (a.vertex_base v)

/-- Each original edge uses the same two global vertex isomorphisms. -/
def endpoints (a : Comparison T N D E) (e : Q.Edge) :
    TotalComparisonData (polynomialTotalSemantics R)
      (vertex T O N.model D.1 D.2 e.1) (vertex T O N.model D.1 D.2 e.2.1)
      (vertex T O N.model E.1 E.2 e.1) (vertex T O N.model E.1 E.2 e.2.1) :=
  ⟨TotalEndpointIso.ofIso (a.vertexIso e.1), TotalEndpointIso.ofIso (a.vertexIso e.2.1)⟩

/-- The original specified index naturality is exactly the E22 theory square. -/
theorem theory_square (a : Comparison T N D E) (e : Q.Edge) :
    (a.endpoints e).TheorySquare (N.edge D.1 D.2 e) (N.edge E.1 E.2 e) := by
  change (N.edge D.1 D.2 e).base ≫
    (TotalEndpointIso.ofIso (a.vertexIso e.2.1)).theoryIso.hom =
    (TotalEndpointIso.ofIso (a.vertexIso e.1)).theoryIso.hom ≫ (N.edge E.1 E.2 e).base
  rw [TotalEndpointIso.ofIso_theoryIso_hom, TotalEndpointIso.ofIso_theoryIso_hom,
    a.vertex_base, a.vertex_base, N.edge_base, N.edge_base]
  exact ((T.edgeTheory e).naturality a.index).symm

/-- Native raw squares recover the original state equation with both actual
compositors and its specified theory-square transport. -/
theorem state_square (a : Comparison T N D E) (e : Q.Edge) :
    (a.endpoints e).StateSquare (N.edge D.1 D.2 e) (N.edge E.1 E.2 e) (a.theory_square e) := by
  have sourceReadout : (a.endpoints e).source.toHom = (a.vertexIso e.1).hom :=
    congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (a.vertexIso e.1))
  have targetReadout : (a.endpoints e).target.toHom = (a.vertexIso e.2.1).hom :=
    congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (a.vertexIso e.2.1))
  have whole : (a.endpoints e).source.toHom ≫ N.edge E.1 E.2 e =
      N.edge D.1 D.2 e ≫ (a.endpoints e).target.toHom := by
    rw [sourceReadout, targetReadout]
    exact a.square e
  obtain ⟨q, hq⟩ := ((a.endpoints e).square_iff _ _).2 whole
  exact hq

/-- Identity retains each original vertex and each original marked vector. -/
def refl (D : Object (O := O)) : Comparison T N D D where
  index := 𝟙 D.1
  vertexIso v := Iso.refl _
  vertex_base v := ((T.theory v).map_id D.1).symm
  square e := by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  shared_source K _ _ v p := by
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
    rfl
  shared_target K _ _ v p := by
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
    rfl
  fixed K _ _ v p := by
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
    rfl
  parameter K _ _ v p := by
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
    rfl

/-- Compose the same shared vertex isomorphisms at every original edge and
marked vector, preserving the specified composite index. -/
def trans (a : Comparison T N D E) (b : Comparison T N E F) : Comparison T N D F where
  index := a.index ≫ b.index
  vertexIso v := a.vertexIso v ≪≫ b.vertexIso v
  vertex_base v := by
    change (a.vertexIso v).hom.base ≫ (b.vertexIso v).hom.base = (T.theory v).map (a.index ≫ b.index)
    rw [a.vertex_base, b.vertex_base, CategoryTheory.Functor.map_comp]
  square e := by
    change ((a.vertexIso e.1).hom ≫ (b.vertexIso e.1).hom) ≫ N.edge _ _ e =
      N.edge _ _ e ≫ ((a.vertexIso e.2.1).hom ≫ (b.vertexIso e.2.1).hom)
    rw [Category.assoc, b.square, ← Category.assoc, a.square, Category.assoc]
  shared_source K _ _ v p := by
    rw [Iso.trans_hom, CategoryTheory.Functor.map_comp]
    change (PolynomialIndexedPoints.functor K).map (b.vertexIso _).hom
      ((PolynomialIndexedPoints.functor K).map (a.vertexIso _).hom _) = _
    rw [a.shared_source, b.shared_source]
    exact congrArg (N.sharedSource.point F.1 F.2 K v)
      (congrFun ((N.sharedSource.labels K v).map_comp a.index b.index) p).symm
  shared_target K _ _ v p := by
    rw [Iso.trans_hom, CategoryTheory.Functor.map_comp]
    change (PolynomialIndexedPoints.functor K).map (b.vertexIso _).hom
      ((PolynomialIndexedPoints.functor K).map (a.vertexIso _).hom _) = _
    rw [a.shared_target, b.shared_target]
    exact congrArg (N.sharedTarget.point F.1 F.2 K v)
      (congrFun ((N.sharedTarget.labels K v).map_comp a.index b.index) p).symm
  fixed K _ _ v p := by
    rw [Iso.trans_hom, CategoryTheory.Functor.map_comp]
    change (PolynomialIndexedPoints.functor K).map (b.vertexIso _).hom
      ((PolynomialIndexedPoints.functor K).map (a.vertexIso _).hom _) = _
    rw [a.fixed, b.fixed]
    exact congrArg (N.fixed.point F.1 F.2 K v)
      (congrFun ((N.fixed.labels K v).map_comp a.index b.index) p).symm
  parameter K _ _ v p := by
    rw [Iso.trans_hom, CategoryTheory.Functor.map_comp]
    change (PolynomialIndexedPoints.functor K).map (b.vertexIso _).hom
      ((PolynomialIndexedPoints.functor K).map (a.vertexIso _).hom _) = _
    rw [a.parameter, b.parameter]
    exact congrArg (N.parameter.point F.1 F.2 K v)
      (congrFun ((N.parameter.labels K v).map_comp a.index b.index) p).symm

/-- The same original inverse map preserves each original marked vector. -/
private theorem inverse_point {C : Type*} [Category C] (L : C ⥤ Type u)
    {X Y : C} (e : X ≅ Y) (x : L.obj X) (y : L.obj Y) (h : L.map e.hom x = y) :
    L.map e.inv y = x :=
  (congrArg (L.map e.inv) h).symm.trans (congrFun (L.mapIso e).hom_inv_id x)

/-- Reverse the original index and every full native vertex isomorphism;
no original diagram generator is required to be invertible. -/
def symm (a : Comparison T N D E) : Comparison T N E D where
  index := inv a.index
  vertexIso v := (a.vertexIso v).symm
  vertex_base v := congrArg Iso.inv (a.vertex_base_iso v)
  square e := by
    apply ((a.vertexIso e.2.1).eq_comp_inv).2
    change ((a.vertexIso e.1).inv ≫ N.edge _ _ e) ≫ (a.vertexIso e.2.1).hom = _
    rw [Category.assoc, ← a.square, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  shared_source K _ _ v p := by
    have h := a.shared_source K v ((N.sharedSource.labels K v).map (inv a.index) p)
    have labels := congrFun ((N.sharedSource.labels K v).mapIso (asIso a.index)).inv_hom_id p
    exact inverse_point (PolynomialIndexedPoints.functor K) (a.vertexIso v) _ _
      (h.trans (congrArg (N.sharedSource.point E.1 E.2 K v) labels))
  shared_target K _ _ v p := by
    have h := a.shared_target K v ((N.sharedTarget.labels K v).map (inv a.index) p)
    have labels := congrFun ((N.sharedTarget.labels K v).mapIso (asIso a.index)).inv_hom_id p
    exact inverse_point (PolynomialIndexedPoints.functor K) (a.vertexIso v) _ _
      (h.trans (congrArg (N.sharedTarget.point E.1 E.2 K v) labels))
  fixed K _ _ v p := by
    have h := a.fixed K v ((N.fixed.labels K v).map (inv a.index) p)
    have labels := congrFun ((N.fixed.labels K v).mapIso (asIso a.index)).inv_hom_id p
    exact inverse_point (PolynomialIndexedPoints.functor K) (a.vertexIso v) _ _
      (h.trans (congrArg (N.fixed.point E.1 E.2 K v) labels))
  parameter K _ _ v p := by
    have h := a.parameter K v ((N.parameter.labels K v).map (inv a.index) p)
    have labels := congrFun ((N.parameter.labels K v).mapIso (asIso a.index)).inv_hom_id p
    exact inverse_point (PolynomialIndexedPoints.functor K) (a.vertexIso v) _ _
      (h.trans (congrArg (N.parameter.point E.1 E.2 K v) labels))

/-- Shared native identities satisfy the original left unit law. -/
theorem refl_trans (a : Comparison T N D E) : (refl D).trans a = a := by
  apply ext (Category.id_comp _)
  funext v
  exact Iso.refl_trans (a.vertexIso v)

/-- Shared native identities satisfy the original right unit law. -/
theorem trans_refl (a : Comparison T N D E) : a.trans (refl E) = a := by
  apply ext (Category.comp_id _)
  funext v
  exact Iso.trans_refl (a.vertexIso v)

/-- Every original occurrence uses the associative shared native composite. -/
theorem trans_assoc (a : Comparison T N D E) (b : Comparison T N E F) (c : Comparison T N F G) :
    (a.trans b).trans c = a.trans (b.trans c) := by
  apply ext (Category.assoc _ _ _)
  funext v
  exact Iso.trans_assoc _ _ _

/-- The original full inverse families cancel at every vertex. -/
theorem symm_trans (a : Comparison T N D E) : a.symm.trans a = refl E := by
  apply ext (IsIso.inv_hom_id a.index)
  funext v
  exact Iso.symm_self_id (a.vertexIso v)

/-- Original forward and inverse maps cancel in the other order as well. -/
theorem trans_symm (a : Comparison T N D E) : a.trans a.symm = refl D := by
  apply ext (IsIso.hom_inv_id a.index)
  funext v
  exact Iso.self_symm_id (a.vertexIso v)

end Comparison

/-- The independent original raw comparisons form their actual groupoid.
This is an explicit definition, so different specified index data do not
install ambiguous instances on the same sigma carrier. -/
def groupoid : Groupoid (Object (O := O)) where
  Hom := Comparison T N
  id := Comparison.refl
  comp := Comparison.trans
  id_comp := Comparison.refl_trans
  comp_id := Comparison.trans_refl
  assoc := Comparison.trans_assoc
  inv := Comparison.symm
  inv_comp := Comparison.symm_trans
  comp_inv := Comparison.trans_symm

end SHIGURE.ConstrainedChanges.PolynomialIndexedNativeComparisons

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals

variable {R : Type u} [CommRing R]
  {X Y : TotalCategory (polynomialTotalSemantics R)}

/-- Assemble the actual total Iso over one specified original theory Iso.
The native data is the independent original state Iso. -/
def stateToTotalIso (α : X.base ≅ Y.base)
    (s : X.fiber ≅ ((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber) :
    {e : X ≅ Y //
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e = α} :=
  ⟨(⟨α, s⟩ : TotalEndpointIso (polynomialTotalSemantics R) X Y).toIso,
    TotalEndpointIso.toIso_baseIso _⟩

/-- All native total isomorphisms over the specified original theory Iso
have exactly one original state Iso. This is derived from the established
total endpoint equivalence, without an extra reconstruction field. -/
def fixedTheoryEndpointEquiv (α : X.base ≅ Y.base) :
    {e : X ≅ Y //
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e = α} ≃
      (X.fiber ≅ ((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber) :=
  (Equiv.ofBijective (stateToTotalIso α) ⟨by
      intro s t same
      have endpoints : (⟨α, s⟩ : TotalEndpointIso (polynomialTotalSemantics R) X Y) = ⟨α, t⟩ :=
        (totalEndpointIsoEquiv (polynomialTotalSemantics R) X Y).injective
          (congrArg Subtype.val same)
      cases endpoints
      rfl,
    by
      rintro ⟨e, same⟩
      subst α
      refine ⟨(TotalEndpointIso.ofIso e).stateIso, ?_⟩
      apply Subtype.ext
      exact TotalEndpointIso.toIso_ofIso e⟩).symm

/-- Full primitive-preserving GL matrices classify all original total
isomorphisms over the specified theory Iso at its original rank equality. -/
def fixedTheoryEndpointMatrixEquiv (α : X.base ≅ Y.base)
    (same : (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber).1 =
      X.fiber.1) :
    {e : X ≅ Y //
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e = α} ≃
      ModelBasisComparison X.fiber.2
        (modelAtRank (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber)
          X.fiber.1 same) :=
  (fixedTheoryEndpointEquiv α).trans (polynomialEndpointStateMatrixEquiv α same)

/-- All original total isomorphisms return after matrix extraction and native
reconstruction, retaining their specified theory and both state families. -/
theorem fixedTheoryEndpointMatrixEquiv_native_recovery (α : X.base ≅ Y.base)
    (same : (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber).1 =
      X.fiber.1)
    (e : {e : X ≅ Y //
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e = α}) :
    (fixedTheoryEndpointMatrixEquiv α same).symm
      ((fixedTheoryEndpointMatrixEquiv α same) e) = e :=
  (fixedTheoryEndpointMatrixEquiv α same).symm_apply_apply e

end SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMatrixComparisons

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedNativeComparisons PolynomialIndexedEndpointMatrices

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} (T : TheoryIndex (I := I) Q)
  {O : I → Type w} (N : NativeData (R := R) T O)

/-- The same actual native vertex, with its original specified index. -/
abbrev totalVertex (D : Object (O := O)) (v : Q.Vertex) :=
  vertex T O N.model D.1 D.2 v

/-- The original theory Iso of a specified index arrow. -/
def indexIso {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    (T.theory v).obj i ≅ (T.theory v).obj j := (T.theory v).mapIso (asIso φ)

variable (ranks : (D E : Object (O := O)) → (φ : D.1 ⟶ E.1) → (v : Q.Vertex) →
  (((polynomialTotalSemantics R).map ((indexIso T φ v).hom).op.toLoc).toFunctor.obj
    (totalVertex T N E v).fiber).1 = (totalVertex T N D v).fiber.1)

/-- Full primitive-preserving GL data at the original supplied rank equality. -/
abbrev BasisAt (D E : Object (O := O)) (φ : D.1 ⟶ E.1) (v : Q.Vertex) :=
  ModelBasisComparison (totalVertex T N D v).fiber.2
    (modelAtRank
      (((polynomialTotalSemantics R).map (indexIso T φ v).hom.op.toLoc).toFunctor.obj
        (totalVertex T N E v).fiber)
      (totalVertex T N D v).fiber.1 (ranks D E φ v))

/-- The established fixed-theory endpoint correspondence is applied to the
same original vertex and its full supplied rank correspondence. -/
def vertexEquiv (D E : Object (O := O)) (φ : D.1 ⟶ E.1) (v : Q.Vertex) :
    {a : totalVertex T N D v ≅ totalVertex T N E v //
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso a = indexIso T φ v} ≃
      BasisAt T N ranks D E φ v :=
  fixedTheoryEndpointMatrixEquiv (R := R)
    (X := totalVertex T N D v) (Y := totalVertex T N E v)
    (indexIso T φ v) (ranks D E φ v)

/-- The comparison data contains precisely the original index arrow and
the full primitive-preserving GL family at each original vertex. -/
structure MatrixData (D E : Object (O := O)) where
  index : D.1 ⟶ E.1
  states (v : Q.Vertex) : BasisAt T N ranks D E index v

namespace MatrixData

variable {T N ranks} {D E : Object (O := O)}

/-- Original index and full GL data determine the unconstrained matrix data. -/
@[ext] theorem ext {a b : MatrixData T N ranks D E}
    (hi : a.index = b.index) (hs : HEq a.states b.states) : a = b := by
  cases a
  cases b
  cases hi
  cases hs
  rfl

/-- Extend the same complete original GL to its full native total Iso. -/
def vertexIso (a : MatrixData T N ranks D E) (v : Q.Vertex) :
    totalVertex T N D v ≅ totalVertex T N E v :=
  ((vertexEquiv T N ranks D E a.index v).symm (a.states v)).val

/-- Native extension retains the original specified theory Iso. -/
theorem vertex_base_iso (a : MatrixData T N ranks D E) (v : Q.Vertex) :
    (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso (a.vertexIso v) =
      indexIso T a.index v :=
  ((vertexEquiv T N ranks D E a.index v).symm (a.states v)).property

/-- The original quotient theory arrow is the base of the extended native map. -/
theorem vertex_base (a : MatrixData T N ranks D E) (v : Q.Vertex) :
    (a.vertexIso v).hom.base = (T.theory v).map a.index :=
  congrArg Iso.hom (a.vertex_base_iso v)

/-- The same whole GL family supplies both endpoints at every original edge. -/
def endpoints (a : MatrixData T N ranks D E) (e : Q.Edge) :
    TotalComparisonData (polynomialTotalSemantics R)
      (totalVertex T N D e.1) (totalVertex T N D e.2.1)
      (totalVertex T N E e.1) (totalVertex T N E e.2.1) :=
  ⟨TotalEndpointIso.ofIso (a.vertexIso e.1), TotalEndpointIso.ofIso (a.vertexIso e.2.1)⟩

/-- The original theory naturality supplies exactly the E22 theory square. -/
theorem theory_square (a : MatrixData T N ranks D E) (e : Q.Edge) :
    (a.endpoints e).TheorySquare (N.edge D.1 D.2 e) (N.edge E.1 E.2 e) := by
  change (N.edge D.1 D.2 e).base ≫
    (TotalEndpointIso.ofIso (a.vertexIso e.2.1)).theoryIso.hom =
    (TotalEndpointIso.ofIso (a.vertexIso e.1)).theoryIso.hom ≫ (N.edge E.1 E.2 e).base
  rw [TotalEndpointIso.ofIso_theoryIso_hom, TotalEndpointIso.ofIso_theoryIso_hom,
    a.vertex_base, a.vertex_base, N.edge_base, N.edge_base]
  exact ((T.edgeTheory e).naturality a.index).symm

/-- Extract full vertex GL data from an arbitrary independent raw comparison. -/
def ofNative (a : Comparison T N D E) : MatrixData T N ranks D E where
  index := a.index
  states v := (vertexEquiv T N ranks D E a.index v)
    ⟨a.vertexIso v, a.vertex_base_iso v⟩

/-- Both original native families and the original theory Iso survive extraction. -/
theorem vertexIso_ofNative (a : Comparison T N D E) (v : Q.Vertex) :
    (ofNative (ranks := ranks) a).vertexIso v = a.vertexIso v :=
  congrArg Subtype.val ((vertexEquiv T N ranks D E a.index v).symm_apply_apply
    ⟨a.vertexIso v, a.vertex_base_iso v⟩)

end MatrixData

/-- Candidate comparisons impose the original all-algebra E22 equation and
all four original marking equations on their full GL data. No completed raw
comparison, whole equivalence, or semantic square is a data field. -/
structure MatrixComparison (D E : Object (O := O)) extends MatrixData T N ranks D E where
  square (e : Q.Edge) (K : Type u) [CommRing K] [Algebra R K]
      (s : (totalVertex T N D e.1).base.obj.signature.SortType)
      (x : Fin ((totalVertex T N D e.1).fiber.1 s) → K) :
    cast (congrArg
      (fun f : (totalVertex T N D e.1).base ⟶ (totalVertex T N E e.2.1).base =>
        Fin ((((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj
          (totalVertex T N E e.2.1).fiber).1 s) → K)
      (toMatrixData.theory_square e).symm)
        (((toMatrixData.endpoints e).rightState (N.edge E.1 E.2 e)).val.app K s x) =
          ((toMatrixData.endpoints e).leftState (N.edge D.1 D.2 e)).val.app K s x
  shared_source (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.sharedSource.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (toMatrixData.vertexIso v).hom
      (N.sharedSource.point D.1 D.2 K v p) =
        N.sharedSource.point E.1 E.2 K v ((N.sharedSource.labels K v).map index p)
  shared_target (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.sharedTarget.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (toMatrixData.vertexIso v).hom
      (N.sharedTarget.point D.1 D.2 K v p) =
        N.sharedTarget.point E.1 E.2 K v ((N.sharedTarget.labels K v).map index p)
  fixed (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.fixed.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (toMatrixData.vertexIso v).hom
      (N.fixed.point D.1 D.2 K v p) =
        N.fixed.point E.1 E.2 K v ((N.fixed.labels K v).map index p)
  parameter (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
      (p : (N.parameter.labels K v).obj D.1) :
    (PolynomialIndexedPoints.functor K).map (toMatrixData.vertexIso v).hom
      (N.parameter.point D.1 D.2 K v p) =
        N.parameter.point E.1 E.2 K v ((N.parameter.labels K v).map index p)

namespace MatrixComparison

variable {T N ranks} {D E : Object (O := O)}

/-- Original index and full vertex GL data determine the candidate comparison. -/
@[ext] theorem ext {a b : MatrixComparison T N ranks D E}
    (h : a.toMatrixData = b.toMatrixData) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- The original candidate equations construct the independent native Hom. -/
def toNative (a : MatrixComparison T N ranks D E) : Comparison T N D E where
  index := a.index
  vertexIso := a.toMatrixData.vertexIso
  vertex_base := a.toMatrixData.vertex_base
  square e := by
    have sq := ((a.toMatrixData.endpoints e).square_iff (N.edge D.1 D.2 e) (N.edge E.1 E.2 e)).1
      ⟨a.toMatrixData.theory_square e,
        (polynomialStateSquare_iff_forall (a.toMatrixData.endpoints e)
          (N.edge D.1 D.2 e) (N.edge E.1 E.2 e) (a.toMatrixData.theory_square e)).2 (a.square e)⟩
    have sourceReadout : (a.toMatrixData.endpoints e).source.toHom =
        (a.toMatrixData.vertexIso e.1).hom :=
      congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (a.toMatrixData.vertexIso e.1))
    have targetReadout : (a.toMatrixData.endpoints e).target.toHom =
        (a.toMatrixData.vertexIso e.2.1).hom :=
      congrArg Iso.hom (TotalEndpointIso.toIso_ofIso (a.toMatrixData.vertexIso e.2.1))
    exact (congrArg (fun h => h ≫ N.edge E.1 E.2 e) sourceReadout).symm.trans
      (sq.trans (congrArg (fun h => N.edge D.1 D.2 e ≫ h) targetReadout))
  shared_source := a.shared_source
  shared_target := a.shared_target
  fixed := a.fixed
  parameter := a.parameter

/-- Every independent native Hom yields full vertex GL data satisfying the
same original all-algebra equations. -/
def ofNative (a : Comparison T N D E) : MatrixComparison T N ranks D E where
  toMatrixData := MatrixData.ofNative a
  square e := by
    apply (polynomialStateSquare_iff_forall ((MatrixData.ofNative (ranks := ranks) a).endpoints e)
      (N.edge D.1 D.2 e) (N.edge E.1 E.2 e)
      ((MatrixData.ofNative (ranks := ranks) a).theory_square e)).1
    have sourceReadout : ((MatrixData.ofNative (ranks := ranks) a).endpoints e).source.toHom =
        (a.vertexIso e.1).hom :=
      (congrArg Iso.hom (TotalEndpointIso.toIso_ofIso
        ((MatrixData.ofNative (ranks := ranks) a).vertexIso e.1))).trans
          (congrArg Iso.hom (MatrixData.vertexIso_ofNative a e.1))
    have targetReadout : ((MatrixData.ofNative (ranks := ranks) a).endpoints e).target.toHom =
        (a.vertexIso e.2.1).hom :=
      (congrArg Iso.hom (TotalEndpointIso.toIso_ofIso
        ((MatrixData.ofNative (ranks := ranks) a).vertexIso e.2.1))).trans
          (congrArg Iso.hom (MatrixData.vertexIso_ofNative a e.2.1))
    have whole : ((MatrixData.ofNative (ranks := ranks) a).endpoints e).source.toHom ≫ N.edge E.1 E.2 e =
        N.edge D.1 D.2 e ≫ ((MatrixData.ofNative (ranks := ranks) a).endpoints e).target.toHom := by
      rw [sourceReadout, targetReadout]
      exact a.square e
    obtain ⟨q, hq⟩ := (((MatrixData.ofNative (ranks := ranks) a).endpoints e).square_iff _ _).2 whole
    exact hq
  shared_source K _ _ v p := by
    rw [MatrixData.vertexIso_ofNative]
    exact a.shared_source K v p
  shared_target K _ _ v p := by
    rw [MatrixData.vertexIso_ofNative]
    exact a.shared_target K v p
  fixed K _ _ v p := by
    rw [MatrixData.vertexIso_ofNative]
    exact a.fixed K v p
  parameter K _ _ v p := by
    rw [MatrixData.vertexIso_ofNative]
    exact a.parameter K v p

/-- The original independent native Hom returns, including its index arrow
and both complete native families at every original vertex. -/
@[simp] theorem toNative_ofNative (a : Comparison T N D E) :
    (ofNative (ranks := ranks) a).toNative = a := by
  refine Comparison.ext ?_ ?_
  · rfl
  · funext v
    exact MatrixData.vertexIso_ofNative a v

/-- Every original full GL family returns after native extension, so no
candidate comparison is omitted by the native classification. -/
@[simp] theorem ofNative_toNative (a : MatrixComparison T N ranks D E) :
    ofNative a.toNative = a := by
  apply ext
  refine MatrixData.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    funext v
    let equiv := vertexEquiv T N ranks D E a.index v
    have same : (⟨a.toMatrixData.vertexIso v, a.toNative.vertex_base_iso v⟩ :
        {e : totalVertex T N D v ≅ totalVertex T N E v //
          (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e =
            indexIso T a.index v}) = equiv.symm (a.states v) := Subtype.ext rfl
    exact (congrArg equiv same).trans (equiv.apply_symm_apply (a.states v))

end MatrixComparison

/-- All original indexed full-GL comparisons and all independent indexed
native comparisons correspond in both directions. -/
def matrixNativeHomEquiv (D E : Object (O := O)) :
    MatrixComparison T N ranks D E ≃ Comparison T N D E where
  toFun := MatrixComparison.toNative
  invFun := MatrixComparison.ofNative
  left_inv := MatrixComparison.ofNative_toNative
  right_inv := MatrixComparison.toNative_ofNative

end SHIGURE.ConstrainedChanges.PolynomialIndexedMatrixComparisons

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedNativeComparisons

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The original polynomial theory at the same vertex of a common finite
shape. Equality elimination only changes its index type. -/
def theoryAtShape (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) : PolynomialTheory.{u} := by
  cases same
  exact diagramPolynomialTheory P v

/-- The original quotient theory arrow of a common-shape generator. -/
def theoryEdgeAtShape (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (e : Q.Edge) :
    theoryAtShape P Q same e.1 ⟶ theoryAtShape P Q same e.2.1 := by
  cases same
  exact ObjectProperty.homMk (Theory.ofInterpretation (P.interpretation e))

/-- The entire original independent native vertex, before taking any
coefficient extraction or completing any comparison. -/
def modelAtShape (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (D : SemanticDiagram P R) (v : Q.Vertex) :
    NaturalModels R (theoryAtShape P Q same v).obj := by
  cases same
  exact ⟨P.rank v, D.models v⟩

/-- The same actual total vertex of the original independent diagram. -/
def totalAtShape (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (D : SemanticDiagram P R) (v : Q.Vertex) :
    TotalCategory (polynomialTotalSemantics R) :=
  ⟨theoryAtShape P Q same v, modelAtShape P Q same D v⟩

/-- The same original state change at the common-shape generator. -/
def edgeAtShape (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (D : SemanticDiagram P R) (e : Q.Edge) :
    totalAtShape P Q same D e.1 ⟶ totalAtShape P Q same D e.2.1 := by
  cases same
  exact diagramTotalChange D e

/-- The extracted graph retains the original theory arrow at every edge. -/
theorem edgeAtShape_base (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (D : SemanticDiagram P R) (e : Q.Edge) :
    (edgeAtShape P Q same D e).base = theoryEdgeAtShape P Q same e := by
  cases same
  rfl

variable {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)

/-- Raw theory maps of the original specified translation indices. Their
only square condition is the original theory naturality, not a state square.
Each object's degree, Law, fixed and extra conditions stay in its original P. -/
structure OriginalTheoryIndex where
  map {i j : I} (φ : i ⟶ j) (v : Q.Vertex) :
    theoryAtShape (P i) Q (same i) v ⟶ theoryAtShape (P j) Q (same j) v
  map_id (i : I) (v : Q.Vertex) : map (𝟙 i) v = 𝟙 _
  map_comp {i j l : I} (φ : i ⟶ j) (ψ : j ⟶ l) (v : Q.Vertex) :
    map (φ ≫ ψ) v = map φ v ≫ map ψ v
  square {i j : I} (φ : i ⟶ j) (e : Q.Edge) :
    map φ e.1 ≫ theoryEdgeAtShape (P j) Q (same j) e =
      theoryEdgeAtShape (P i) Q (same i) e ≫ map φ e.2.1

/-- The original index data gives the core's theory functors and the same
original theory squares, using all its original quotient arrows. -/
def OriginalTheoryIndex.toTheoryIndex (T : OriginalTheoryIndex P Q same) : TheoryIndex (I := I) Q where
  theory v := {
    obj i := theoryAtShape (P i) Q (same i) v
    map φ := T.map φ v
    map_id i := T.map_id i v
    map_comp φ ψ := T.map_comp φ ψ v }
  edgeTheory e := {
    app i := theoryEdgeAtShape (P i) Q (same i) e
    naturality {i j} φ := T.square (i := i) (j := j) φ e }

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMatrixComparisons

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedNativeComparisons

universe c₁ c₂ h₁ h₂

/-- Transport the independently proved Hom bijections before instantiating
their concrete matrix/model types. This keeps category-law checking on
opaque Hom data and the existing native groupoid operations. -/
private def homTransportGroupoid {A : Type c₁} {B : Type c₂} [Groupoid.{h₂} B]
    (F : A → B) (H : A → A → Type h₁)
    (e : (a b : A) → H a b ≃ (F a ⟶ F b)) : Groupoid.{h₁} A where
  Hom := H
  id a := (e a a).symm (𝟙 (F a))
  comp {a b c} f g := (e a c).symm (e a b f ≫ e b c g)
  id_comp f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Category.id_comp]
  comp_id f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Category.comp_id]
  assoc f g h := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Category.assoc]
  inv {a b} f := (e b a).symm (Groupoid.inv (e a b f))
  inv_comp f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Groupoid.inv_comp]
  comp_inv f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Groupoid.comp_inv]

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} (T : TheoryIndex (I := I) Q)
  {O : I → Type w} (N : NativeData (R := R) T O)
  (ranks : (D E : Object (O := O)) → (φ : D.1 ⟶ E.1) → (v : Q.Vertex) →
    (((polynomialTotalSemantics R).map ((indexIso T φ v).hom).op.toLoc).toFunctor.obj
      (totalVertex T N E v).fiber).1 = (totalVertex T N D v).fiber.1)
  (C : Type u) (objectMap : C → Object (O := O))

/-- The candidate carrier has full explicit GL Hom data. Its groupoid laws
are derived by the proved native Hom correspondence, not supplied as input.
The original index data stays explicit and installs no global instance. -/
def candidateGroupoid : Groupoid.{u} C := by
  letI : Groupoid (Object (O := O)) := PolynomialIndexedNativeComparisons.groupoid (R := R) T N
  exact homTransportGroupoid objectMap
    (fun c d => MatrixComparison T N ranks (objectMap c) (objectMap d))
    (fun c d => matrixNativeHomEquiv (R := R) T N ranks (objectMap c) (objectMap d))

section Evaluation

/-- The same full GL data evaluates into the independently constructed
original native groupoid with its specified index arrows. -/
def candidateEvaluation :
    letI := candidateGroupoid T N ranks C objectMap
    letI := PolynomialIndexedNativeComparisons.groupoid (R := R) T N
    C ⥤ Object (O := O) := by
  letI := candidateGroupoid T N ranks C objectMap
  letI := PolynomialIndexedNativeComparisons.groupoid (R := R) T N
  exact {
    obj := objectMap
    map := MatrixComparison.toNative (R := R) (T := T) (N := N) (ranks := ranks)
    map_id c := (matrixNativeHomEquiv (R := R) T N ranks _ _).right_inv (Comparison.refl (objectMap c))
    map_comp a b := (matrixNativeHomEquiv (R := R) T N ranks _ _).right_inv (a.toNative.trans b.toNative) }

/-- Every native Hom of the original independent objects is recovered from
all vertex GL matrices; both complete inverse laws are derived. -/
def candidateEvaluationFullyFaithful :
    letI := candidateGroupoid T N ranks C objectMap
    letI := PolynomialIndexedNativeComparisons.groupoid (R := R) T N
    (candidateEvaluation T N ranks C objectMap).FullyFaithful := by
  letI := candidateGroupoid T N ranks C objectMap
  letI := PolynomialIndexedNativeComparisons.groupoid (R := R) T N
  exact {
    preimage := MatrixComparison.ofNative (R := R) (T := T) (N := N) (ranks := ranks)
    map_preimage := MatrixComparison.toNative_ofNative (R := R) (T := T) (N := N) (ranks := ranks)
    preimage_map := MatrixComparison.ofNative_toNative (R := R) (T := T) (N := N) (ranks := ranks) }

end Evaluation

end SHIGURE.ConstrainedChanges.PolynomialIndexedMatrixComparisons

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The prescribed original rank at a common-shape vertex. -/
def rankAtShape (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) :
    (theoryAtShape P Q same v).obj.signature.SortType → ℕ := by
  cases same
  exact P.rank v

/-- The actual original model has exactly its original prescribed ranks. -/
theorem modelAtShape_rank (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (D : SemanticDiagram P R) (v : Q.Vertex) :
    (modelAtShape P Q same D v).1 = rankAtShape P Q same v := by
  cases same
  rfl

variable {I : Type u} [Groupoid.{u} I] (P : I → PolynomialDiagramSpec k)
  (Q : FiniteDiagramPresentation.{u}) (same : ∀ i, (P i).shape = Q)
  (T : OriginalTheoryIndex P Q same)

/-- The original sort/rank correspondence supplies the exact owning-row
rank normalization for every original pair of independent objects. It does
not infer a rank equation from a native or module isomorphism. -/
theorem original_rank_comparison
    (rankMap : ∀ {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
      (s : (theoryAtShape (P i) Q (same i) v).obj.signature.SortType),
      rankAtShape (P j) Q (same j) v (Theory.sortMap (T.map φ v).hom s) =
        rankAtShape (P i) Q (same i) v s)
    (D E : Σ i, SemanticDiagram (P i) R) (φ : D.1 ⟶ E.1) (v : Q.Vertex) :
    (((polynomialTotalSemantics R).map (T.map φ v).op.toLoc).toFunctor.obj
      (modelAtShape (P E.1) Q (same E.1) E.2 v)).1 =
        (modelAtShape (P D.1) Q (same D.1) D.2 v).1 := by
  calc
    _ = (modelAtShape (P E.1) Q (same E.1) E.2 v).1 ∘ Theory.sortMap (T.map φ v).hom :=
      PolynomialIndexedPoints.pullback_rank _ _
    _ = rankAtShape (P E.1) Q (same E.1) v ∘ Theory.sortMap (T.map φ v).hom :=
      congrArg (fun r => r ∘ Theory.sortMap (T.map φ v).hom)
        (modelAtShape_rank (P E.1) Q (same E.1) E.2 v)
    _ = rankAtShape (P D.1) Q (same D.1) v := funext (rankMap φ v)
    _ = _ := (modelAtShape_rank (P D.1) Q (same D.1) D.2 v).symm

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k]

/-- The original shared-source declaration names, before adding any vector. -/
def SharedSourceNames (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) : Type u := by
  cases same
  exact Σ e : {e : P.shape.Edge // e.1 = v},
    {s : (P.signature e.val.1).SortType // s ∈ P.sharedSorts e.val}

/-- The original shared-source name refers to its actual original sort. -/
def sharedSourceSort (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) (p : SharedSourceNames P Q same v) :
    (theoryAtShape P Q same v).obj.signature.SortType := by
  cases same
  rcases p with ⟨⟨e, atVertex⟩, s⟩
  subst v
  exact s.val

/-- The original shared-target occurrences retain their original source declaration. -/
def SharedTargetNames (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) : Type u := by
  cases same
  exact Σ e : {e : P.shape.Edge // e.2.1 = v},
    {s : (P.signature e.val.1).SortType // s ∈ P.sharedSorts e.val}

/-- The shared-target position is its actual originally interpreted sort. -/
def sharedTargetSort (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) (p : SharedTargetNames P Q same v) :
    (theoryAtShape P Q same v).obj.signature.SortType := by
  cases same
  rcases p with ⟨⟨e, atVertex⟩, s⟩
  subst v
  exact (P.interpretation e).onSort s.val

/-- The original fixed block and fixed-signature sort labels. -/
def FixedNames (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) : Type u := by
  cases same
  exact Σ f : {f : P.FixedBlock // P.fixedVertex f = v}, (P.fixedSignature f.val).SortType

/-- Every fixed label reads its actual original fixed-name sort. -/
def fixedSort (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) (p : FixedNames P Q same v) :
    (theoryAtShape P Q same v).obj.signature.SortType := by
  cases same
  rcases p with ⟨⟨f, atVertex⟩, s⟩
  subst v
  exact (P.fixedNames f).val.onSort s

/-- Retained parameter names are the original Pi names at their actual vertex. -/
def ParameterNames (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) : Type u := by
  cases same
  exact {p : P.Parameter // P.parameterVertex p = v}

/-- A retained parameter name refers to its original parameter sort. -/
def parameterSort (P : PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
    (same : P.shape = Q) (v : Q.Vertex) (p : ParameterNames P Q same v) :
    (theoryAtShape P Q same v).obj.signature.SortType := by
  cases same
  rcases p with ⟨p, atVertex⟩
  subst v
  exact P.parameterSort p

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory

variable {I : Type u} [Groupoid.{u} I]

/-- Original indexed sort labels together with their prescribed rank. Rank
correspondence is supplied by the original index, independently of models. -/
structure RankedLabels where
  labels : I ⥤ Type u
  rank (i : I) : labels.obj i → ℕ
  rank_map {i j : I} (φ : i ⟶ j) (p : labels.obj i) : rank j (labels.map φ p) = rank i p

/-- Extend the original label action to every full state vector by the
original rank cast. No native comparison or arbitrary vector action is input. -/
def RankedLabels.vectors (L : RankedLabels (I := I)) (K : Type u) : I ⥤ Type u where
  obj i := Σ p : L.labels.obj i, Fin (L.rank i p) → K
  map {i j} φ p := ⟨L.labels.map φ p.1,
    cast (congrArg (fun n => Fin n → K) (L.rank_map φ p.1).symm) p.2⟩
  map_id i := by
    funext ⟨p, x⟩
    refine Sigma.ext (congrFun (L.labels.map_id i) p) ?_
    exact cast_heq _ x
  map_comp {i j l} φ ψ := by
    funext ⟨p, x⟩
    refine Sigma.ext (congrFun (L.labels.map_comp φ ψ) p) ?_
    exact (cast_heq _ x).trans
      (((cast_heq _ (cast (congrArg (fun n => Fin n → K) (L.rank_map φ p).symm) x)).trans
        (cast_heq _ x)).symm)

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedNativeComparisons

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q) (T : OriginalTheoryIndex P Q same)
  (Name : I → Q.Vertex → Type u)
  (position : (i : I) → (v : Q.Vertex) → Name i v →
    (theoryAtShape (P i) Q (same i) v).obj.signature.SortType)

/-- Original declaration-name correspondence of the specified index. Only
original names and their actual sort correspondence occur here; neither
full vector actions nor native comparison conditions are inputs. -/
structure OriginalNameIndex where
  map {i j : I} (φ : i ⟶ j) (v : Q.Vertex) : Name i v → Name j v
  map_id (i : I) (v : Q.Vertex) : map (𝟙 i) v = id
  map_comp {i j l : I} (φ : i ⟶ j) (ψ : j ⟶ l) (v : Q.Vertex) :
    map (φ ≫ ψ) v = map ψ v ∘ map φ v
  sort_map {i j : I} (φ : i ⟶ j) (v : Q.Vertex) (p : Name i v) :
    Theory.sortMap (T.map φ v).hom (position i v p) = position j v (map φ v p)

variable {P Q same T Name position}
  (A : OriginalNameIndex P Q same T Name position)
  (rankMap : ∀ {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
    (s : (theoryAtShape (P i) Q (same i) v).obj.signature.SortType),
    rankAtShape (P j) Q (same j) v (Theory.sortMap (T.map φ v).hom s) =
      rankAtShape (P i) Q (same i) v s)

/-- Original name correspondences retain their actual Pi name types. -/
def OriginalNameIndex.toFunctor (v : Q.Vertex) : I ⥤ Type u where
  obj i := Name i v
  map φ := A.map φ v
  map_id i := A.map_id i v
  map_comp φ ψ := A.map_comp φ ψ v

/-- The original name and rank correspondences produce the actual ranked
labels; the equality is read from the original Pi ranks and original α. -/
def OriginalNameIndex.toRankedLabels (v : Q.Vertex) : RankedLabels (I := I) where
  labels := A.toFunctor v
  rank i p := rankAtShape (P i) Q (same i) v (position i v p)
  rank_map {i j} φ p :=
    (congrArg (rankAtShape (P j) Q (same j) v) (A.sort_map φ v p)).symm.trans
      (rankMap φ v (position i v p))

variable {R : Type u} [CommRing R] [Algebra k R]

/-- Actual full-vector marking data is constructed from original Pi
declarations, α-sort correspondence and prescribed rank casts. A completed
state marking action is not a field of OriginalNameIndex. -/
def OriginalNameIndex.toStatePins :
    StatePins (OriginalTheoryIndex.toTheoryIndex (P := P) (Q := Q) (same := same) T)
      (fun i => SemanticDiagram (P i) R)
      (fun i D v => modelAtShape (P i) Q (same i) D v) where
  labels K _ _ v := (A.toRankedLabels rankMap v).vectors K
  point i D K _ _ v p :=
    ⟨position i v p.1,
      cast (congrArg (fun n => Fin n → K)
        (congrFun (modelAtShape_rank (P i) Q (same i) D v) (position i v p.1)).symm) p.2⟩

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedNativeComparisons

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  (P : I → PolynomialDiagramSpec k) (Q : FiniteDiagramPresentation.{u})
  (same : ∀ i, (P i).shape = Q)

/-- The specified original theory and declaration-name correspondences.
Ranks are read from the original Pi fields. Objects retain all Pi degree,
Law, fixed, extra, and unit conditions; no action on completed models or
completed semantic comparison is input. -/
structure OriginalDiagramIndex where
  theory : OriginalTheoryIndex P Q same
  rank_map {i j : I} (φ : i ⟶ j) (v : Q.Vertex)
      (s : (theoryAtShape (P i) Q (same i) v).obj.signature.SortType) :
    rankAtShape (P j) Q (same j) v (Theory.sortMap (theory.map φ v).hom s) =
      rankAtShape (P i) Q (same i) v s
  sharedSource : OriginalNameIndex P Q same theory
    (fun i v => SharedSourceNames (P i) Q (same i) v)
    (fun i v => sharedSourceSort (P i) Q (same i) v)
  sharedTarget : OriginalNameIndex P Q same theory
    (fun i v => SharedTargetNames (P i) Q (same i) v)
    (fun i v => sharedTargetSort (P i) Q (same i) v)
  fixed : OriginalNameIndex P Q same theory
    (fun i v => FixedNames (P i) Q (same i) v)
    (fun i v => fixedSort (P i) Q (same i) v)
  parameter : OriginalNameIndex P Q same theory
    (fun i v => ParameterNames (P i) Q (same i) v)
    (fun i v => parameterSort (P i) Q (same i) v)

variable {R : Type u} [CommRing R] [Algebra k R]

omit [Groupoid I] in
/-- The actual original parameter value on every coefficient algebra. -/
def parameterNamePoint (i : I) (D : SemanticDiagram (P i) R)
    (K : Type u) [CommRing K] [Algebra R K] (v : Q.Vertex)
    (p : ParameterNames (P i) Q (same i) v) :
    PolynomialIndexedPoints.Points K (totalAtShape (P i) Q (same i) D v) := by
  have shapeEq := same i
  cases shapeEq
  rcases p with ⟨p, atVertex⟩
  subst v
  exact ⟨(P i).parameterSort p, fun j => algebraMap R K (D.parameters p j)⟩

variable {P Q same} (T : OriginalDiagramIndex P Q same)

/-- All native data and all four marking families are built from the actual
original Pi models, generator maps, declarations and retained parameters. -/
def OriginalDiagramIndex.nativeData :
    NativeData (R := R)
      (OriginalTheoryIndex.toTheoryIndex (P := P) (Q := Q) (same := same) T.theory)
      (fun i => SemanticDiagram (P i) R) where
  model i D v := modelAtShape (P i) Q (same i) D v
  edge i D e := edgeAtShape (P i) Q (same i) D e
  edge_base i D e := edgeAtShape_base (P i) Q (same i) D e
  sharedSource := T.sharedSource.toStatePins T.rank_map
  sharedTarget := T.sharedTarget.toStatePins T.rank_map
  fixed := T.fixed.toStatePins T.rank_map
  parameter := {
    labels _ _ _ v := T.parameter.toFunctor v
    point i D K _ _ v p := parameterNamePoint (P := P) (Q := Q) (same := same) i D K v p }

end SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedBasisReindex

open CategoryTheory PolynomialRealizations

variable {R : Type u} [CommRing R]

/-- The original prescribed rank equality transports the full GL, including
its inverse, by the standard equality of its finite coordinate type. -/
def rankCast {n m : ℕ} (same : n = m) :
    Matrix.GeneralLinearGroup (Fin n) R ≃* Matrix.GeneralLinearGroup (Fin m) R := by
  cases same
  exact MulEquiv.refl _

/-- Every transported original matrix entry has its two explicit Fin casts. -/
theorem rankCast_entry {n m : ℕ} (same : n = m)
    (G : Matrix.GeneralLinearGroup (Fin n) R) (j l : Fin m) :
    ((rankCast same G : Matrix.GeneralLinearGroup (Fin m) R) : Matrix (Fin m) (Fin m) R) j l =
      (G : Matrix (Fin n) (Fin n) R) (Fin.cast same.symm j) (Fin.cast same.symm l) := by
  cases same
  rfl

/-- Reindex the following full GL at the original translated middle sort,
then apply the original rank equality. This is the first factor of the
heterogeneous comparison product. -/
def reindex {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) (G : PolynomialBasisFamily R n) : PolynomialBasisFamily R m :=
  fun s => rankCast (same s) (G (f s))

/-- Reindexing preserves the complete original identity GL family. -/
theorem reindex_one {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) :
    reindex f same (1 : PolynomialBasisFamily R n) = 1 := by
  funext s
  exact (rankCast (same s)).map_one

/-- Reindexing preserves the original GL product, without any nonzero-rank
or nonzero-ring condition. -/
theorem reindex_mul {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) (G H : PolynomialBasisFamily R n) :
    reindex f same (G * H) = reindex f same G * reindex f same H := by
  funext s
  exact (rankCast (same s)).map_mul (G (f s)) (H (f s))

/-- The original inverse GL family is reindexed by exactly the same rank casts. -/
theorem reindex_inv {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) (G : PolynomialBasisFamily R n) :
    reindex f same G⁻¹ = (reindex f same G)⁻¹ := by
  funext s
  exact map_inv (rankCast (same s)) (G (f s))

end SHIGURE.ConstrainedChanges.PolynomialIndexedBasisReindex

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedBasisReindex
open CategoryTheory PolynomialRealizations

variable {R : Type u} [CommRing R]

/-- A single original GL acts by its existing natural extension. -/
def scalarNatural {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) R)
    (K : Type u) [CommRing K] [Algebra R K] (x : Fin n → K) : Fin n → K :=
  NaturalLinearStateFamily.app
    (PolynomialBasisFamily.natural (R := R) (m := fun _ : PUnit.{u+1} => n)
      (fun _ : PUnit.{u+1} => G)) K PUnit.unit x

/-- Rank equality transports the original GL action on both sides. -/
theorem rankCast_natural {n m : ℕ} (same : n = m)
    (G : Matrix.GeneralLinearGroup (Fin n) R)
    (K : Type u) [CommRing K] [Algebra R K] (x : Fin m → K) :
    scalarNatural (rankCast same G) K x =
      cast (congrArg (fun n => Fin n → K) same)
        (scalarNatural G K (cast (congrArg (fun n => Fin n → K) same.symm) x)) := by
  cases same
  rfl

/-- The following GL acts at the original translated sort with its exact
rank casts, before multiplying by the preceding matrix. -/
theorem reindex_natural {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) (G : PolynomialBasisFamily R n)
    (K : Type u) [CommRing K] [Algebra R K] (s : σ) (x : Fin (m s) → K) :
    (reindex f same G).natural.app K s x =
      cast (congrArg (fun n => Fin n → K) (same s))
        (G.natural.app K (f s) (cast (congrArg (fun n => Fin n → K) (same s).symm) x)) := by
  change scalarNatural (rankCast (same s) (G (f s))) K x =
    cast (congrArg (fun n => Fin n → K) (same s))
      (scalarNatural (G (f s)) K (cast (congrArg (fun n => Fin n → K) (same s).symm) x))
  exact rankCast_natural (same s) (G (f s)) K x

/-- The same whole vector is transported coherently through two original
rank equalities. No coordinate or inverse component is discarded. -/
private theorem cast_vector_middle {n m l : ℕ} (h : n = m) (q : l = n)
    {K : Type u} (x : Fin n → K) :
    cast (congrArg (fun n => Fin n → K) (q.trans h).symm)
        (cast (congrArg (fun n => Fin n → K) h) x) =
      cast (congrArg (fun n => Fin n → K) q.symm) x := by
  cases h
  cases q
  rfl

/-- Original sort and full state vector carried by a rank-compatible GL. -/
def basisPoints {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) (G : PolynomialBasisFamily R m)
    (K : Type u) [CommRing K] [Algebra R K] :
    (Σ s, Fin (m s) → K) → (Σ t, Fin (n t) → K)
  | ⟨s,x⟩ => ⟨f s, cast (congrArg (fun n => Fin n → K) (same s).symm)
      (G.natural.app K s x)⟩

/-- Original matrix multiplication and sort/rank reindexing act by the
same composite on all original state vectors. -/
theorem basisPoints_comp {σ τ υ : Type u} (f : σ → τ) (g : τ → υ)
    {m : σ → ℕ} {n : τ → ℕ} {p : υ → ℕ}
    (hf : ∀ s, n (f s) = m s) (hg : ∀ t, p (g t) = n t)
    (G : PolynomialBasisFamily R m) (H : PolynomialBasisFamily R n)
    (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints (g ∘ f) (fun s => (hg (f s)).trans (hf s)) (reindex f hf H * G) K =
      basisPoints g hg H K ∘ basisPoints f hf G K := by
  funext ⟨s,x⟩
  change (⟨g (f s), _⟩ : Σ t, Fin (p t) → K) = ⟨g (f s), _⟩
  apply congrArg (fun y : Fin (p (g (f s))) → K => (⟨g (f s),y⟩ : Σ t, Fin (p t) → K))
  rw [PolynomialBasisFamily.natural_mul, NaturalLinearStateFamily.comp_app, reindex_natural]
  exact cast_vector_middle (hf s) (hg (f s)) _

/-- The original identity GL acts identically on labelled vectors. -/
theorem basisPoints_one {σ : Type u} {m : σ → ℕ}
    (same : ∀ s, m (id s) = m s) (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints id same (1 : PolynomialBasisFamily R m) K = id := by
  funext ⟨s,x⟩
  simp only [basisPoints, PolynomialBasisFamily.natural_one]
  rfl

/-- Equality of the original sort map changes no matrix action; the two
rank proofs are proof-irrelevant after this one typed sort equality. -/
theorem basisPoints_congr_sort {σ τ : Type u} {f g : σ → τ}
    {m : σ → ℕ} {n : τ → ℕ} (sameSort : f = g)
    (hf : ∀ s, n (f s) = m s) (hg : ∀ s, n (g s) = m s)
    (G : PolynomialBasisFamily R m) (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints f hf G K = basisPoints g hg G K := by
  cases sameSort
  rfl

/-- All-algebra labelled-vector actions determine every original full GL
entry; this uses the existing independent natural-family extraction. -/
theorem basisPoints_injective {σ τ : Type u} (f : σ → τ) {m : σ → ℕ} {n : τ → ℕ}
    (same : ∀ s, n (f s) = m s) {G H : PolynomialBasisFamily R m}
    (h : ∀ (K : Type u) [CommRing K] [Algebra R K],
      basisPoints f same G K = basisPoints f same H K) : G = H := by
  have natural : G.natural = H.natural := by
    apply NaturalLinearStateFamily.ext
    intro K inst alg s x
    have point := (Sigma.mk.inj (congrFun (h K) ⟨s,x⟩)).2
    exact (cast_bijective (congrArg (fun n => Fin n → K) (same s).symm)).injective (eq_of_heq point)
  have matrices := congrArg NaturalLinearStateFamily.matrices natural
  rw [PolynomialBasisFamily.natural_matrices, PolynomialBasisFamily.natural_matrices] at matrices
  funext s
  apply Units.ext
  exact congrFun matrices s

end SHIGURE.ConstrainedChanges.PolynomialIndexedBasisReindex

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices
open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  PolynomialIndexedBasisReindex

variable {R : Type u} [CommRing R]
  {X Y : TotalCategory (polynomialTotalSemantics R)}

/-- The prescribed endpoint rank gives exactly the original transported-sort
rank equality, without inferring ranks from a module isomorphism. -/
def acrossRanks (f : X.base ⟶ Y.base)
    (same : (((polynomialTotalSemantics R).map f.op.toLoc).toFunctor.obj Y.fiber).1 = X.fiber.1)
    (s : X.base.obj.signature.SortType) : Y.fiber.1 (Theory.sortMap f.hom s) = X.fiber.1 s :=
  (congrFun (PolynomialIndexedPoints.pullback_rank f Y.fiber) s).symm.trans (congrFun same s)

/-- The inverse of the total-endpoint equivalence reads the original whole
state Iso, so forward extraction is not assumed to reduce definitionally. -/
theorem fixedTheoryEndpointEquiv_ofIso (e : X ≅ Y) :
    fixedTheoryEndpointEquiv
        ((Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e) ⟨e,rfl⟩ =
      (TotalEndpointIso.ofIso e).stateIso := by
  apply (fixedTheoryEndpointEquiv
    ((Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e)).symm.injective
  rw [Equiv.symm_apply_apply]
  change (⟨e,rfl⟩ : {a : X ≅ Y //
    (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso a =
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso e}) =
      stateToTotalIso _ (TotalEndpointIso.ofIso e).stateIso
  apply Subtype.ext
  exact (TotalEndpointIso.toIso_ofIso e).symm

/-- A finite-vector equality transport has its original inverse Fin index. -/
private theorem cast_vector_apply {n m : ℕ} (h : n = m) {K : Type u}
    (x : Fin n → K) (j : Fin m) :
    cast (congrArg (fun n => Fin n → K) h) x j = x (Fin.cast h.symm j) := by
  cases h
  rfl

/-- The pullback-rank and prescribed-rank transports compose on the same vector. -/
private theorem cast_vector_triangle {a b c : ℕ} (p : a = c) (h : a = b)
    {K : Type u} (x : Fin a → K) :
    cast (congrArg (fun n => Fin n → K) (p.symm.trans h).symm)
        (cast (congrArg (fun n => Fin n → K) h) x) =
      cast (congrArg (fun n => Fin n → K) p) x := by
  cases h
  cases p
  rfl

/-- Reading a vector after the original rank equality gives precisely the
coordinate formula of the established endpoint GL extraction. -/
private theorem endpoint_natural_cast (e : X ≅ Y)
    (same : (((polynomialTotalSemantics R).map e.hom.base.op.toLoc).toFunctor.obj Y.fiber).1 = X.fiber.1)
    (K : Type u) [CommRing K] [Algebra R K] (s : X.base.obj.signature.SortType)
    (x : Fin (X.fiber.1 s) → K) :
    (polynomialEndpointMatrices (TotalEndpointIso.ofIso e) same).natural.app K s x =
      cast (congrArg (fun n => Fin n → K) (congrFun same s))
        (e.hom.fiber.val.app K s x) := by
  funext j
  have point := isoAtRankMatrices_hom same (TotalEndpointIso.ofIso e).stateIso K s x j
  rw [TotalEndpointIso.ofIso_stateIso_hom] at point
  refine point.trans ?_
  exact (cast_vector_apply (congrFun same s) (e.hom.fiber.val.app K s x) j).symm

/-- Full GL extraction reads exactly the original native total-point map. -/
theorem endpoint_basisPoints (e : X ≅ Y)
    (same : (((polynomialTotalSemantics R).map e.hom.base.op.toLoc).toFunctor.obj Y.fiber).1 = X.fiber.1)
    (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints (Theory.sortMap e.hom.base.hom) (acrossRanks e.hom.base same)
      (polynomialEndpointMatrices (TotalEndpointIso.ofIso e) same) K =
        PolynomialIndexedPoints.map K e.hom := by
  funext ⟨s,x⟩
  change (⟨Theory.sortMap e.hom.base.hom s,_⟩ : PolynomialIndexedPoints.Points K Y) =
    ⟨Theory.sortMap e.hom.base.hom s,_⟩
  apply congrArg (fun y : Fin (Y.fiber.1 (Theory.sortMap e.hom.base.hom s)) → K =>
    (⟨Theory.sortMap e.hom.base.hom s,y⟩ : PolynomialIndexedPoints.Points K Y))
  rw [endpoint_natural_cast]
  exact cast_vector_triangle
    (congrFun (PolynomialIndexedPoints.pullback_rank e.hom.base Y.fiber) s)
    (congrFun same s) (e.hom.fiber.val.app K s x)

/-- The specified-theory full-GL correspondence has the same original point
map as its whole native Iso, before any concrete diagram is substituted. -/
theorem fixedTheoryEndpointMatrixEquiv_basisPoints (α : X.base ≅ Y.base)
    (same : (((polynomialTotalSemantics R).map α.hom.op.toLoc).toFunctor.obj Y.fiber).1 = X.fiber.1)
    (e : {a : X ≅ Y //
      (Pseudofunctor.CoGrothendieck.forget (polynomialTotalSemantics R)).mapIso a = α})
    (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints (Theory.sortMap α.hom.hom) (acrossRanks α.hom same)
      ((fixedTheoryEndpointMatrixEquiv α same) e).matrices K =
        PolynomialIndexedPoints.map K e.val.hom := by
  rcases e with ⟨e,h⟩
  cases h
  change basisPoints _ _
    ((polynomialEndpointStateMatrixEquiv _ same)
      ((fixedTheoryEndpointEquiv _) ⟨e,rfl⟩)).matrices K = _
  rw [fixedTheoryEndpointEquiv_ofIso]
  exact endpoint_basisPoints e same K

end SHIGURE.ConstrainedChanges.PolynomialIndexedEndpointMatrices

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedMatrixComparisons
open CategoryTheory PolynomialRealizations SemanticChanges PolynomialTotalTerminals
  SemanticChanges.CompletionCandidates PolynomialIndexedNativeComparisons
  PolynomialIndexedEndpointMatrices PolynomialIndexedBasisReindex

variable {R : Type u} [CommRing R] {I : Type u} [Groupoid.{u} I]
  {Q : FiniteDiagramPresentation.{u}} (T : TheoryIndex (I := I) Q)
  {O : I → Type w} (N : NativeData (R := R) T O)
  (ranks : (D E : Object (O := O)) → (φ : D.1 ⟶ E.1) → (v : Q.Vertex) →
    (((polynomialTotalSemantics R).map (indexIso T φ v).hom.op.toLoc).toFunctor.obj
      (totalVertex T N E v).fiber).1 = (totalVertex T N D v).fiber.1)

/-- The reindexing equality is the given original rank at the actual α sort. -/
def vertexRank {D E : Object (O := O)} (φ : D.1 ⟶ E.1) (v : Q.Vertex) :
    ∀ s, (totalVertex T N E v).fiber.1 (Theory.sortMap ((T.theory v).map φ).hom s) =
      (totalVertex T N D v).fiber.1 s :=
  acrossRanks (X := totalVertex T N D v) (Y := totalVertex T N E v)
    ((T.theory v).map φ) (ranks D E φ v)

/-- The original extracted whole GL has the independent native point action. -/
theorem ofNative_states_basisPoints {D E : Object (O := O)} (a : Comparison T N D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints (Theory.sortMap ((T.theory v).map a.index).hom) (vertexRank (D := D) (E := E) T N ranks a.index v)
      ((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices K =
        PolynomialIndexedPoints.map K (a.vertexIso v).hom :=
  fixedTheoryEndpointMatrixEquiv_basisPoints (indexIso T a.index v) (ranks D E a.index v)
    ⟨a.vertexIso v,a.vertex_base_iso v⟩ K

/-- Every original candidate GL has the original extended native point action;
this is the established all-Hom inverse law applied to the extracted readout. -/
theorem states_basisPoints {D E : Object (O := O)} (a : MatrixComparison T N ranks D E)
    (v : Q.Vertex) (K : Type u) [CommRing K] [Algebra R K] :
    basisPoints (Theory.sortMap ((T.theory v).map a.index).hom)
      (vertexRank (D := D) (E := E) T N ranks a.index v)
      (a.states v).matrices K =
        PolynomialIndexedPoints.map K (a.toMatrixData.vertexIso v).hom := by
  have read := ofNative_states_basisPoints T N ranks a.toNative v K
  rw [MatrixComparison.ofNative_toNative] at read
  exact read

/-- The full original identity comparison has identity GL at every vertex. -/
theorem ofNative_refl_states_matrices (D : Object (O := O)) (v : Q.Vertex) :
    ((MatrixComparison.ofNative (ranks := ranks) (Comparison.refl (T := T) (N := N) D)).states v).matrices = 1 := by
  apply basisPoints_injective (Theory.sortMap ((T.theory v).map (𝟙 D.1)).hom)
    (vertexRank (D := D) (E := D) T N ranks (𝟙 D.1) v)
  intro K inst alg
  have left := ofNative_states_basisPoints T N ranks (Comparison.refl (T := T) (N := N) D) v K
  have right : basisPoints (Theory.sortMap ((T.theory v).map (𝟙 D.1)).hom)
      (vertexRank (D := D) (E := D) T N ranks (𝟙 D.1) v) (1 : PolynomialBasisFamily R (totalVertex T N D v).fiber.1) K = id := by
    have sortId : Theory.sortMap ((T.theory v).map (𝟙 D.1)).hom = id := by
      rw [CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, Theory.sortMap_id]
    exact (basisPoints_congr_sort sortId
      (vertexRank (D := D) (E := D) T N ranks (𝟙 D.1) v) (fun _ => rfl)
      (1 : PolynomialBasisFamily R (totalVertex T N D v).fiber.1) K).trans
        (basisPoints_one (R := R) (m := (totalVertex T N D v).fiber.1) (fun _ => rfl) K)
  exact left.trans ((PolynomialIndexedPoints.map_id K (totalVertex T N D v)).trans right.symm)

/-- Original GL composition is the following matrix, reindexed at the
preceding α sort and its original rank equality, times the preceding matrix. -/
theorem ofNative_trans_states_matrices {D E F : Object (O := O)}
    (a : Comparison T N D E) (b : Comparison T N E F) (v : Q.Vertex) :
    ((MatrixComparison.ofNative (ranks := ranks) (a.trans b)).states v).matrices =
      (fun s =>
        (reindex (Theory.sortMap ((T.theory v).map a.index).hom)
          (vertexRank (D := D) (E := E) T N ranks a.index v)
          ((MatrixComparison.ofNative (ranks := ranks) b).states v).matrices) s *
        ((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices s) := by
  apply basisPoints_injective
    (Theory.sortMap ((T.theory v).map b.index).hom ∘ Theory.sortMap ((T.theory v).map a.index).hom)
    (fun s => (vertexRank (D := E) (E := F) T N ranks b.index v _).trans (vertexRank (D := D) (E := E) T N ranks a.index v s))
  intro K inst alg
  have left := ofNative_states_basisPoints T N ranks (a.trans b) v K
  have algebra := basisPoints_comp
    (Theory.sortMap ((T.theory v).map a.index).hom)
    (Theory.sortMap ((T.theory v).map b.index).hom)
    (vertexRank (D := D) (E := E) T N ranks a.index v) (vertexRank (D := E) (E := F) T N ranks b.index v)
    ((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices
    ((MatrixComparison.ofNative (ranks := ranks) b).states v).matrices K
  have native : PolynomialIndexedPoints.map K ((a.trans b).vertexIso v).hom =
      PolynomialIndexedPoints.map K (b.vertexIso v).hom ∘
        PolynomialIndexedPoints.map K (a.vertexIso v).hom :=
    PolynomialIndexedPoints.map_comp K _ _
  have direct := left.trans native
  rw [← ofNative_states_basisPoints T N ranks b v K,
    ← ofNative_states_basisPoints T N ranks a v K] at direct
  have typed : basisPoints
      (Theory.sortMap ((T.theory v).map b.index).hom ∘ Theory.sortMap ((T.theory v).map a.index).hom)
      (fun s => (vertexRank (D := E) (E := F) T N ranks b.index v _).trans (vertexRank (D := D) (E := E) T N ranks a.index v s))
      ((MatrixComparison.ofNative (ranks := ranks) (a.trans b)).states v).matrices K =
        basisPoints (Theory.sortMap ((T.theory v).map b.index).hom) (vertexRank (D := E) (E := F) T N ranks b.index v)
          ((MatrixComparison.ofNative (ranks := ranks) b).states v).matrices K ∘
        basisPoints (Theory.sortMap ((T.theory v).map a.index).hom) (vertexRank (D := D) (E := E) T N ranks a.index v)
          ((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices K := by
    have sortComp : Theory.sortMap ((T.theory v).map (a.trans b).index).hom =
        Theory.sortMap ((T.theory v).map b.index).hom ∘
          Theory.sortMap ((T.theory v).map a.index).hom := by
      change Theory.sortMap ((T.theory v).map (a.index ≫ b.index)).hom = _
      rw [CategoryTheory.Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, Theory.sortMap_comp]
    exact (basisPoints_congr_sort sortComp
      (vertexRank (D := D) (E := F) T N ranks (a.trans b).index v)
      (fun s => (vertexRank (D := E) (E := F) T N ranks b.index v _).trans
        (vertexRank (D := D) (E := E) T N ranks a.index v s))
      ((MatrixComparison.ofNative (ranks := ranks) (a.trans b)).states v).matrices K).symm.trans direct
  exact typed.trans algebra.symm

/-- The inverse GL is the original matrix inverse reindexed at the inverse
α sort and its prescribed original rank equality. -/
theorem ofNative_symm_states_matrices {D E : Object (O := O)}
    (a : Comparison T N D E) (v : Q.Vertex) :
    ((MatrixComparison.ofNative (ranks := ranks) a.symm).states v).matrices =
      reindex (Theory.sortMap ((T.theory v).map (inv a.index)).hom)
        (vertexRank (D := E) (E := D) T N ranks (inv a.index) v)
        (((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices)⁻¹ := by
  let M : PolynomialBasisFamily R (totalVertex T N E v).fiber.1 :=
    reindex (Theory.sortMap ((T.theory v).map (inv a.index)).hom)
      (vertexRank (D := E) (E := D) T N ranks (inv a.index) v)
      ((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices
  let G : PolynomialBasisFamily R (totalVertex T N E v).fiber.1 :=
    ((MatrixComparison.ofNative (ranks := ranks) a.symm).states v).matrices
  have product : (fun s => M s * G s) = (1 : PolynomialBasisFamily R (totalVertex T N E v).fiber.1) := by
    have composite := ofNative_trans_states_matrices T N ranks a.symm a v
    have cancel := congrArg
      (fun c : Comparison T N E E => ((MatrixComparison.ofNative (ranks := ranks) c).states v).matrices)
      (Comparison.symm_trans a)
    exact composite.symm.trans (cancel.trans (ofNative_refl_states_matrices T N ranks E v))
  have inverse : G = (fun s => (M s)⁻¹) := by
    funext s
    have point : M s * G s = 1 := congrFun product s
    calc
      G s = 1 * G s := (one_mul (G s)).symm
      _ = ((M s)⁻¹ * M s) * G s := by rw [inv_mul_cancel]
      _ = (M s)⁻¹ * (M s * G s) := mul_assoc _ _ _
      _ = (M s)⁻¹ := by rw [point, mul_one]
  funext s
  exact (congrFun inverse s).trans (congrFun (reindex_inv
    (Theory.sortMap ((T.theory v).map (inv a.index)).hom)
    (vertexRank (D := E) (E := D) T N ranks (inv a.index) v)
    ((MatrixComparison.ofNative (ranks := ranks) a).states v).matrices) s).symm

/-- The constructed candidate identity has the literal full identity GL. -/
theorem candidateGroupoid_id_states_matrices (C : Type u) (objectMap : C → Object (O := O))
    (c : C) (v : Q.Vertex) :
    letI := candidateGroupoid T N ranks C objectMap
    ((𝟙 c : c ⟶ c).states v).matrices = 1 := by
  letI := candidateGroupoid T N ranks C objectMap
  change ((MatrixComparison.ofNative (ranks := ranks)
    (Comparison.refl (T := T) (N := N) (objectMap c))).states v).matrices = 1
  exact ofNative_refl_states_matrices T N ranks (objectMap c) v

/-- Actual candidate composition has the full GL product at the original
translated middle sort, with the original prescribed rank transport. -/
theorem candidateGroupoid_comp_states_matrices (C : Type u) (objectMap : C → Object (O := O))
    (c d e : C) :
    letI := candidateGroupoid T N ranks C objectMap
    ∀ (a : c ⟶ d) (b : d ⟶ e) (v : Q.Vertex),
      ((a ≫ b).states v).matrices =
        (fun s =>
          (reindex (Theory.sortMap ((T.theory v).map a.index).hom)
            (vertexRank (D := objectMap c) (E := objectMap d) T N ranks a.index v)
            (b.states v).matrices) s * (a.states v).matrices s) := by
  letI := candidateGroupoid T N ranks C objectMap
  intro a b v
  change ((MatrixComparison.ofNative (ranks := ranks) (a.toNative.trans b.toNative)).states v).matrices = _
  have law := ofNative_trans_states_matrices T N ranks a.toNative b.toNative v
  have readA := congrArg
    (fun x : MatrixComparison T N ranks (objectMap c) (objectMap d) => (x.states v).matrices)
    (MatrixComparison.ofNative_toNative (R := R) (T := T) (N := N) (ranks := ranks) a)
  have readB := congrArg
    (fun x : MatrixComparison T N ranks (objectMap d) (objectMap e) => (x.states v).matrices)
    (MatrixComparison.ofNative_toNative (R := R) (T := T) (N := N) (ranks := ranks) b)
  dsimp only at readA readB
  rw [readA, readB] at law
  exact law

/-- The actual candidate inverse has the inverse original GL reindexed at
exactly the original inverse theory-sort map and original rank equality. -/
theorem candidateGroupoid_inv_states_matrices (C : Type u) (objectMap : C → Object (O := O))
    (c d : C) :
    letI := candidateGroupoid T N ranks C objectMap
    ∀ (a : c ⟶ d) (v : Q.Vertex),
      ((inv a).states v).matrices =
        reindex (Theory.sortMap ((T.theory v).map (inv a.index)).hom)
          (vertexRank (D := objectMap d) (E := objectMap c) T N ranks (inv a.index) v)
          ((a.states v).matrices)⁻¹ := by
  letI := candidateGroupoid T N ranks C objectMap
  intro a v
  rw [← Groupoid.inv_eq_inv a]
  change ((MatrixComparison.ofNative (ranks := ranks) a.toNative.symm).states v).matrices = _
  have law := ofNative_symm_states_matrices T N ranks a.toNative v
  have readA := congrArg
    (fun x : MatrixComparison T N ranks (objectMap c) (objectMap d) => (x.states v).matrices)
    (MatrixComparison.ofNative_toNative (R := R) (T := T) (N := N) (ranks := ranks) a)
  dsimp only at readA
  rw [readA] at law
  exact law

end SHIGURE.ConstrainedChanges.PolynomialIndexedMatrixComparisons
