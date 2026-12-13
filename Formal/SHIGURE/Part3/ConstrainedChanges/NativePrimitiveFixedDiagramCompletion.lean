import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveTensorDiagramMode

/-! # Primitive fixed-theory completions in the actual native categories

Independent raw vertices, original H and fixed A/B are separated from their
identity, composition and fixed-edge Laws. The local all-Hom classifier
assembles the ordinary diagram; its inverse reads every native completion.
Independent original vertex isomorphisms and all edge/fixed equations
classify every comparison. Concrete classifiers below use existing native
models, including the shared-fixed condition on all prescribed sorts.
-/

universe c hc r j hj k hk u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges

variable {C : Type c} [Category.{hc} C]
  (Raw : C → C → Type r) (hom : ∀ A B, Raw A B ≃ (A ⟶ B))
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ C)

/-- Independent original native vertices, raw H and fixed A/B, before any diagram Laws are imposed. -/
structure NativePrimitiveFixedData where
  /-- The original model at each shared vertex. -/
  vertex : J → C
  /-- Every independently supplied primitive-preserving original H. -/
  edge : ∀ {i l : J}, (i ⟶ l) → Raw (vertex i) (vertex l)
  /-- Both original fixed maps and their inverse equations in the existing native model category. -/
  fixedIso : ∀ q, vertex (ι.obj q) ≅ fixed.obj q

namespace NativePrimitiveFixedData
variable {Raw ι fixed} (D : NativePrimitiveFixedData Raw ι fixed)

/-- Exactly the original identity, composition and fixed-edge equations; these are properties of the raw data. -/
structure Laws : Prop where
  /-- Every original identity H evaluates to the native identity. -/
  identity (i : J) : hom _ _ (D.edge (𝟙 i)) = 𝟙 (D.vertex i)
  /-- Every original composite evaluates at the same original middle model. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    hom _ _ (D.edge (f ≫ g)) = hom _ _ (D.edge f) ≫ hom _ _ (D.edge g)
  /-- Every fixed edge commutes with the full original fixed A/B. -/
  fixedNaturality {q s : K} (f : q ⟶ s) :
    hom _ _ (D.edge (ι.map f)) ≫ (D.fixedIso s).hom = (D.fixedIso q).hom ≫ fixed.map f

/-- The original raw H and their Laws generate the actual native model-valued functor. -/
def toFunctor (law : D.Laws hom) : J ⥤ C where
  obj := D.vertex
  map f := hom _ _ (D.edge f)
  map_id := law.identity
  map_comp := law.composition

/-- The original A/B and fixed-edge equations generate the entire native fixed identification. -/
def identification (law : D.Laws hom) : ι ⋙ D.toFunctor hom law ≅ fixed :=
  NatIso.ofComponents D.fixedIso (fun f => law.fixedNaturality f)

/-- Evaluate independent original native data in the existing completion groupoid. -/
def evaluate (law : D.Laws hom) : DiagramCompletion ι fixed :=
  diagramCompletionObj ι fixed (D.toFunctor hom law) (D.identification hom law)

end NativePrimitiveFixedData

/-- Original native data satisfying their separately stated diagram Laws. -/
abbrev LawfulNativePrimitiveFixedData :=
  {D : NativePrimitiveFixedData Raw ι fixed // D.Laws hom}

/-- The whole evaluation on lawful original native packets. -/
def nativePrimitiveFixedEval (D : LawfulNativePrimitiveFixedData Raw hom ι fixed) : DiagramCompletion ι fixed :=
  D.val.evaluate hom D.property

/-- Original native packets with the actual composition and inversion of all completion comparisons. -/
abbrev NativePrimitiveFixedCompletion :=
  InducedCategory (DiagramCompletion ι fixed) (nativePrimitiveFixedEval Raw hom ι fixed)

/-- Read every actual native completion into its original vertices, every raw H and every original fixed A/B. -/
def readNativePrimitiveFixedCompletion (X : DiagramCompletion ι fixed) :
    LawfulNativePrimitiveFixedData Raw hom ι fixed :=
  ⟨{ vertex := X.fst.of.obj
     edge f := (hom _ _).symm (X.fst.of.map f)
     fixedIso q := (fixedIdentification ι fixed X).app q }, {
    identity i := by simpa only [Equiv.apply_symm_apply] using X.fst.of.map_id i
    composition f g := by simpa only [Equiv.apply_symm_apply] using X.fst.of.map_comp f g
    fixedNaturality f := by
      simpa only [Equiv.apply_symm_apply] using (fixedIdentification ι fixed X).hom.naturality f }⟩

/-- All original edge data are read literally by the local full-Hom inverse. -/
theorem readNativePrimitiveFixedCompletion_edge (X : DiagramCompletion ι fixed)
    {i l : J} (f : i ⟶ l) :
    (readNativePrimitiveFixedCompletion Raw hom ι fixed X).val.edge f = (hom _ _).symm (X.fst.of.map f) := rfl

/-- Re-evaluating the read original edges gives the entire same native diagram, componentwise. -/
def nativePrimitiveFixedReadDiagramIso (X : DiagramCompletion ι fixed) :
    (readNativePrimitiveFixedCompletion Raw hom ι fixed X).val.toFunctor hom
      (readNativePrimitiveFixedCompletion Raw hom ι fixed X).property ≅ X.fst.of :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    change hom _ _ ((hom _ _).symm (X.fst.of.map f)) ≫ 𝟙 _ = 𝟙 _ ≫ X.fst.of.map f
    rw [Equiv.apply_symm_apply, Category.comp_id, Category.id_comp])

/-- The complete native completion is recovered, including every original fixed identification component. -/
def nativePrimitiveFixedReadIso (X : DiagramCompletion ι fixed) :
    nativePrimitiveFixedEval Raw hom ι fixed (readNativePrimitiveFixedCompletion Raw hom ι fixed X) ≅ X :=
  CategoricalPullback.mkIso (Core.isoMk (nativePrimitiveFixedReadDiagramIso Raw hom ι fixed X)) (Iso.refl _) (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext q
    change (𝟙 _) ≫ (fixedIdentification ι fixed X).hom.app q =
      (fixedIdentification ι fixed X).hom.app q ≫ (𝟙 _)
    rw [Category.id_comp, Category.comp_id])

/-- Theorem 8.12 for original fixed-theory native models: all primitive packets present all actual completions. -/
def nativePrimitiveFixedCompletionEquivalence :
    NativePrimitiveFixedCompletion Raw hom ι fixed ≌ DiagramCompletion ι fixed :=
  inducedDiagramRecoveryEquivalence (nativePrimitiveFixedEval Raw hom ι fixed)
    (readNativePrimitiveFixedCompletion Raw hom ι fixed) (nativePrimitiveFixedReadIso Raw hom ι fixed)

/-- Reading an evaluated packet restores every whole original primitive H. -/
theorem read_evaluate_nativePrimitiveFixed_edge (D : NativePrimitiveFixedCompletion Raw hom ι fixed)
    {i l : J} (f : i ⟶ l) :
    (readNativePrimitiveFixedCompletion Raw hom ι fixed (nativePrimitiveFixedEval Raw hom ι fixed D)).val.edge f =
      D.val.edge f := (hom _ _).symm_apply_apply (D.val.edge f)

namespace NativePrimitiveFixedCompletion
variable {Raw hom ι fixed}

/-- Independent native vertex isomorphisms and every original edge/fixed equation. -/
structure Comparison (D E : NativePrimitiveFixedCompletion Raw hom ι fixed) where
  /-- Every original invertible native state map, in both directions. -/
  vertexIso : ∀ i, D.val.vertex i ≅ E.val.vertex i
  /-- Each independently given original primitive H commutes with the two original endpoint maps. -/
  edge {i l : J} (f : i ⟶ l) :
    hom _ _ (D.val.edge f) ≫ (vertexIso l).hom = (vertexIso i).hom ≫ hom _ _ (E.val.edge f)
  /-- The complete original fixed identification equation. -/
  fixed (q : K) : (vertexIso (ι.obj q)).hom ≫ (E.val.fixedIso q).hom = (D.val.fixedIso q).hom

namespace Comparison
variable {D E : NativePrimitiveFixedCompletion Raw hom ι fixed}

/-- Original endpoint maps determine every component of the independent comparison packet. -/
@[ext] theorem ext {a b : Comparison D E} (same : ∀ i, a.vertexIso i = b.vertexIso i) : a = b := by
  have h := funext same
  cases a
  cases b
  cases h
  rfl

/-- Assemble all original comparison components into the whole actual native comparison. -/
def toSemantic (a : Comparison D E) : nativePrimitiveFixedEval Raw hom ι fixed D ⟶
    nativePrimitiveFixedEval Raw hom ι fixed E :=
  endpointFiberHom (diagramRestriction ι) (Core.mk fixed)
    (Core.isoMk (NatIso.ofComponents a.vertexIso (fun f => a.edge f))).hom (by
      apply Core.hom_ext
      apply NatTrans.ext
      funext q
      exact a.fixed q)

/-- Read all original endpoint maps and equations from every actual native comparison. -/
def ofSemantic (f : nativePrimitiveFixedEval Raw hom ι fixed D ⟶ nativePrimitiveFixedEval Raw hom ι fixed E) :
    Comparison D E where
  vertexIso i := f.fst.iso.app i
  edge g := f.fst.iso.hom.naturality g
  fixed q := by
    have h := endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f
    exact congrArg (fun g : (diagramRestriction ι).obj (nativePrimitiveFixedEval Raw hom ι fixed D).fst ⟶
      Core.mk fixed => g.iso.hom.app q) h

/-- Reading a generated native comparison restores every original endpoint and every edge/fixed equation. -/
theorem ofSemantic_toSemantic (a : Comparison D E) : ofSemantic a.toSemantic = a := ext (fun _ => rfl)

/-- Constructing the comparison read from any actual Hom returns that complete original Hom. -/
theorem toSemantic_ofSemantic (f : nativePrimitiveFixedEval Raw hom ι fixed D ⟶
    nativePrimitiveFixedEval Raw hom ι fixed E) : (ofSemantic f).toSemantic = f := by
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply NatTrans.ext
    funext i
    rfl
  · exact Subsingleton.elim _ _

/-- Independent original comparisons classify every native completion Hom in both directions. -/
def homEquiv (D E : NativePrimitiveFixedCompletion Raw hom ι fixed) : Comparison D E ≃ (D ⟶ E) where
  toFun a := InducedCategory.homMk a.toSemantic
  invFun f := ofSemantic f.hom
  left_inv := ofSemantic_toSemantic
  right_inv f := InducedCategory.hom_ext (toSemantic_ofSemantic f.hom)

/-- The local all-Hom inverse also recovers the original primitive family of each independent comparison component. -/
theorem vertex_raw_recovery (a : Comparison D E) (i : J) :
    hom _ _ ((hom _ _).symm (a.vertexIso i).hom) = (a.vertexIso i).hom :=
  (hom _ _).apply_symm_apply (a.vertexIso i).hom

end Comparison
end NativePrimitiveFixedCompletion

/-- Changing only the codomain along a proved native identity-pullback equality preserves the entire Hom set. -/
private def nativeFixedTargetEquiv {A B D : C} (same : B = D) : (A ⟶ B) ≃ (A ⟶ D) := by
  subst D
  exact Equiv.refl _

section ActualNativeModes

/-- All shared-fixed primitive variable families, with their original fixed-sort identity condition, classify all native H. -/
def closedFixedNativeHomEquiv {S : Signature.{u}} (D : Structure S) (P : ClosedFixedTheory S)
    (A B : P.fixedModels D) : LiteralMixed.LawfulVariableMaps (𝟙 P) D A B ≃ (A ⟶ B) :=
  (LiteralMixed.fixedHomEquiv (𝟙 P) D A B).trans
    (nativeFixedTargetEquiv (Functor.congr_obj (ClosedFixedTheory.pullback_id D P) B))

/-- Fixed-theory shared-fixed raw packets use every original native fixed model and every primitive variable H. -/
abbrev ClosedFixedNativeData {S : Signature.{u}} (D : Structure S) (P : ClosedFixedTheory S)
    {J' : Type j} [Category.{hj} J'] {K' : Type k} [Category.{hk} K']
    (ι' : K' ⥤ J') (fixed' : K' ⥤ P.fixedModels D) :=
  NativePrimitiveFixedData (C := P.fixedModels D) (fun A B : P.fixedModels D => LiteralMixed.LawfulVariableMaps (𝟙 P) D A B) ι' fixed'

/-- The shared-fixed native completion presentation consumes its internally proved primitive all-Hom classifier. -/
abbrev ClosedFixedNativeCompletion {S : Signature.{u}} (D : Structure S) (P : ClosedFixedTheory S)
    {J' : Type j} [Category.{hj} J'] {K' : Type k} [Category.{hk} K']
    (ι' : K' ⥤ J') (fixed' : K' ⥤ P.fixedModels D) :=
  NativePrimitiveFixedCompletion (C := P.fixedModels D) (fun A B : P.fixedModels D => LiteralMixed.LawfulVariableMaps (𝟙 P) D A B)
    (closedFixedNativeHomEquiv D P) ι' fixed'

/-- All original copying primitive families classify every fixed-theory native sheaf Hom. -/
def copyingFixedNativeHomEquiv (X : Scheme.{u}) (T : Theory.{u}) (A B : CopyingTheory.Models T X) :
    CopyingTheory.PrimitiveModelMap (Interpretation.identity T) A B ≃ (A ⟶ B) :=
  (CopyingTheory.PrimitiveModelMap.modelHomEquiv (Interpretation.identity T) A B).trans
    (nativeFixedTargetEquiv (Functor.congr_obj (CopyingTheory.pullback_identity X) B))

/-- Fixed copying raw packets keep the original independently chosen locally split sheaf models. -/
abbrev CopyingFixedNativeData (X : Scheme.{u}) (T : Theory.{u})
    {J' : Type j} [Category.{hj} J'] {K' : Type k} [Category.{hk} K']
    (ι' : K' ⥤ J') (fixed' : K' ⥤ CopyingTheory.Models T X) :=
  NativePrimitiveFixedData (C := CopyingTheory.Models T X) (fun A B : CopyingTheory.Models T X => CopyingTheory.PrimitiveModelMap (Interpretation.identity T) A B) ι' fixed'

/-- All fixed-theory copying completions use the original primitive-preserving sheaf classifier. -/
abbrev CopyingFixedNativeCompletion (X : Scheme.{u}) (T : Theory.{u})
    {J' : Type j} [Category.{hj} J'] {K' : Type k} [Category.{hk} K']
    (ι' : K' ⥤ J') (fixed' : K' ⥤ CopyingTheory.Models T X) :=
  NativePrimitiveFixedCompletion (C := CopyingTheory.Models T X) (fun A B : CopyingTheory.Models T X => CopyingTheory.PrimitiveModelMap (Interpretation.identity T) A B)
    (copyingFixedNativeHomEquiv X T) ι' fixed'

/-- Every original tensor linear family with its primitive equations is exactly a fixed-theory native arrow. -/
def tensorFixedNativeHomEquiv (base : Type u) [CommRing base] (R : CommAlgCat.{u} base)
    (P : TensorTheory.Presentation base) (A B : SHIGURE.SemanticChanges.TensorTheory.Models P R) :
    TensorStructure.Hom A.obj B.obj ≃ (A ⟶ B) where
  toFun H := ObjectProperty.homMk H
  invFun H := H.hom
  left_inv _ := rfl
  right_inv _ := ObjectProperty.hom_ext _ rfl

/-- Fixed tensor packets keep all original module carriers, Laws and primitive linear maps. -/
abbrev TensorFixedNativeData (base : Type u) [CommRing base] (R : CommAlgCat.{u} base)
    (P : TensorTheory.Presentation base)
    {J' : Type j} [Category.{hj} J'] {K' : Type k} [Category.{hk} K']
    (ι' : K' ⥤ J') (fixed' : K' ⥤ SHIGURE.SemanticChanges.TensorTheory.Models P R) :=
  NativePrimitiveFixedData (C := SHIGURE.SemanticChanges.TensorTheory.Models P R) (fun A B : SHIGURE.SemanticChanges.TensorTheory.Models P R => TensorStructure.Hom A.obj B.obj) ι' fixed'

/-- All fixed-theory tensor completions use the actual full primitive linear-map classifier. -/
abbrev TensorFixedNativeCompletion (base : Type u) [CommRing base] (R : CommAlgCat.{u} base)
    (P : TensorTheory.Presentation base)
    {J' : Type j} [Category.{hj} J'] {K' : Type k} [Category.{hk} K']
    (ι' : K' ⥤ J') (fixed' : K' ⥤ SHIGURE.SemanticChanges.TensorTheory.Models P R) :=
  NativePrimitiveFixedCompletion (C := SHIGURE.SemanticChanges.TensorTheory.Models P R) (fun A B : SHIGURE.SemanticChanges.TensorTheory.Models P R => TensorStructure.Hom A.obj B.obj)
    (tensorFixedNativeHomEquiv base R P) ι' fixed'

end ActualNativeModes

end SHIGURE.ConstrainedChanges

namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SemanticChanges

section ActualNativeEquivalences
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)

/-- Every shared-fixed native completion is recovered from original variable H and fixed A/B, including every native comparison. -/
def closedFixedNativeCompletionEquivalence {S : Signature.{u}} (D : Structure S) (P : ClosedFixedTheory S)
    (fixed : K ⥤ P.fixedModels D) : ClosedFixedNativeCompletion D P ι fixed ≌ DiagramCompletion ι fixed :=
  nativePrimitiveFixedCompletionEquivalence (C := P.fixedModels D) _ (closedFixedNativeHomEquiv D P) ι fixed

/-- Every copying fixed-theory completion and native sheaf comparison is presented by its original primitive families. -/
def copyingFixedNativeCompletionEquivalence (X : Scheme.{u}) (T : Theory.{u})
    (fixed : K ⥤ CopyingTheory.Models T X) : CopyingFixedNativeCompletion X T ι fixed ≌ DiagramCompletion ι fixed :=
  nativePrimitiveFixedCompletionEquivalence (C := CopyingTheory.Models T X) _ (copyingFixedNativeHomEquiv X T) ι fixed

/-- Every tensor fixed-theory completion and primitive linear comparison is recovered in the existing module-model category. -/
def tensorFixedNativeCompletionEquivalence (base : Type u) [CommRing base] (R : CommAlgCat.{u} base)
    (P : TensorTheory.Presentation base) (fixed : K ⥤ SHIGURE.SemanticChanges.TensorTheory.Models P R) :
    TensorFixedNativeCompletion base R P ι fixed ≌ DiagramCompletion ι fixed :=
  nativePrimitiveFixedCompletionEquivalence (C := SHIGURE.SemanticChanges.TensorTheory.Models P R) _
    (tensorFixedNativeHomEquiv base R P) ι fixed

end ActualNativeEquivalences

end SHIGURE.ConstrainedChanges
