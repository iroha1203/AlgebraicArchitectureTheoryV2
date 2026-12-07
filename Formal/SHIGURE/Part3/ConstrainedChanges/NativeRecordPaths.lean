import Formal.SHIGURE.Part3.ConstrainedChanges.VariableNativeRuleRecords
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNervePathsTransport

/-! # Original admissible records in the semantic nerve

The source groupoid retains the original chosen interpretation, primitive
structures, fixed data and witness. The nerve functor reads their actual
TotalModel arrows. It retains every vertex comparison but deliberately does
not claim to recover decorations from semantic arrows.
-/

universe u c ch e eh

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeRecordPaths

open CategoryTheory SHIGURE.SemanticChanges VariableNativeRecords

/-- Evaluate a concatenation while its ambient category is still abstract. -/
private theorem concat_evaluate {C : Type c} [Category.{ch} C]
    {E : Type e} [Groupoid.{eh} E] (F : E ⥤ ChangeGroupoid C)
    {n m : ℕ} (x : GeneralChangePath F n) (y : GeneralChangePath F m)
    (glue : (x.vertex (Fin.last n)).of ≅ (y.vertex 0).of) :
    ((generalJoinEvaluate F n m).obj (generalConcat F x y (Core.isoMk glue))).of.hom =
      ((generalPathEvaluate F n).obj x).of.hom ≫ glue.hom ≫
        ((generalPathEvaluate F m).obj y).of.hom := rfl


/-- A single chosen edge, constructed before any concrete category is substituted. -/
private def edgePath {C : Type c} [Category.{ch} C]
    {E : Type e} [Groupoid.{eh} E] (F : E ⥤ ChangeGroupoid C) (x : E) : GeneralChangePath F 1 where
  vertex k := if k = 0 then ⟨(F.obj x).of.left⟩ else ⟨(F.obj x).of.right⟩
  edge _ := x
  sourceIso k := by
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact Iso.refl _
  targetIso k := by
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact Iso.refl _

/-- The abstract one-edge evaluator reads exactly the given arrow. -/
private theorem edgePath_evaluate {C : Type c} [Category.{ch} C]
    {E : Type e} [Groupoid.{eh} E] (F : E ⥤ ChangeGroupoid C) (x : E) :
    ((generalPathEvaluate F 1).obj (edgePath F x)).of.hom = (F.obj x).of.hom := by
  change (ComposableArrows.mkOfObjOfMapSucc
    (fun q => ((edgePath F x).vertex q).of) (edgePath F x).adjacent).map' 0 1 = _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ 0 (by decide)]
  change 𝟙 _ ≫ (F.obj x).of.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Evaluate an abstract composable pair without expanding a concrete model category. -/
private theorem edgePair_evaluate {C : Type c} [Category.{ch} C]
    {E : Type e} [Groupoid.{eh} E] (F : E ⥤ ChangeGroupoid C) (x y : E)
    (glue : (F.obj x).of.right ≅ (F.obj y).of.left) :
    ((generalJoinEvaluate F 1 1).obj
      (generalConcat F (edgePath F x) (edgePath F y) (Core.isoMk glue))).of.hom =
      (F.obj x).of.hom ≫ glue.hom ≫ (F.obj y).of.hom := by
  have result := concat_evaluate F (edgePath F x) (edgePath F y) glue
  rw [edgePath_evaluate, edgePath_evaluate] at result
  exact result

/-- Read an evaluated pair as a whole arrow before specializing dependent endpoints. -/
private theorem edgePair_evaluate_arrow {C : Type c} [Category.{ch} C]
    {E : Type e} [Groupoid.{eh} E] (F : E ⥤ ChangeGroupoid C) (x y : E)
    (glue : (F.obj x).of.right ≅ (F.obj y).of.left) :
    ((generalJoinEvaluate F 1 1).obj
      (generalConcat F (edgePath F x) (edgePath F y) (Core.isoMk glue))).of =
      Arrow.mk ((F.obj x).of.hom ≫ glue.hom ≫ (F.obj y).of.hom) :=
  congrArg (fun f => Arrow.mk f) (edgePair_evaluate F x y glue)

variable {S T : Theory.{u}} (J : Decorations S T) (extra : Raw J → Prop)

/-- Insert each actual witnessed edge in the finite semantic diagram. -/
def toNerve (n : ℕ) : GeneralChangePath (realChangeFunctor J extra) n ⥤
    ChangeNerveGroupoid TotalModel n :=
  Core.functorToCore (generalPathDiagram (realChangeFunctor J extra) n)

/-- Each nerve vertex is the original Part I total model, with its original theory. -/
@[simp] theorem toNerve_vertex (n : ℕ) (x : GeneralChangePath (realChangeFunctor J extra) n)
    (k : Fin (n + 1)) : ((toNerve J extra n).obj x).of.obj k = (x.vertex k).of := rfl

/-- All original vertex comparison maps survive, including nonidentity maps. -/
@[simp] theorem toNerve_map_vertex (n : ℕ)
    {x y : GeneralChangePath (realChangeFunctor J extra) n} (a : x ⟶ y)
    (k : Fin (n + 1)) : (((toNerve J extra n).map a).iso.app k).hom =
      (a.vertex k).iso.hom := rfl

/-- The adjacent nerve arrow uses the original semantic map and both supplied identifications. -/
theorem toNerve_adjacent (n : ℕ) (x : GeneralChangePath (realChangeFunctor J extra) n)
    (k : Fin n) :
    changeNerveEdge ((toNerve J extra n).obj x) k.castSucc k.succ
      (by change k.val ≤ k.val + 1; exact Nat.le_succ _) =
      (x.sourceIso k).hom ≫ totalState J extra (x.edge k) ≫ (x.targetIso k).hom := by
  change (ComposableArrows.mkOfObjOfMapSucc (fun q => (x.vertex q).of) x.adjacent).map'
    k.val (k.val + 1) = x.adjacent k
  exact ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ k.val k.isLt

/-- The record of a one-step path is the original independently admissible output. -/
def single (x : Adm J extra) : GeneralChangePath (realChangeFunctor J extra) 1 :=
  edgePath (realChangeFunctor J extra) x

/-- Evaluation of a single real record recovers its original TotalModel state map. -/
theorem single_evaluate (x : Adm J extra) :
    ((generalPathEvaluate (realChangeFunctor J extra) 1).obj (single J extra x)).of.hom =
      totalState J extra x := by
  change (ComposableArrows.mkOfObjOfMapSucc
    (fun q => ((single J extra x).vertex q).of) (single J extra x).adjacent).map' 0 1 = _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ 0 (by decide)]
  change 𝟙 _ ≫ totalState J extra x ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- Empty real-record paths evaluate to the identity of the supplied actual model. -/
theorem empty_evaluate (A : TotalModel) :
    ((generalPathEvaluate (realChangeFunctor J extra) 0).obj
      (generalEmptyPath (realChangeFunctor J extra) ⟨A⟩)).of.hom = 𝟙 A :=
  generalPathEvaluate_zero _ _

/-- Two composable records retain the specified middle comparison. -/
def pair (x y : Adm J extra)
    (glue : ((realChangeFunctor J extra).obj x).of.right ≅ ((realChangeFunctor J extra).obj y).of.left) :
    GeneralPathJoin (realChangeFunctor J extra) 1 1 :=
  generalConcat _ (single J extra x) (single J extra y) (Core.isoMk glue)

/-- The genuine two-edge evaluation is composition of the original two model arrows. -/
theorem pair_evaluate (x y : Adm J extra)
    (glue : ((realChangeFunctor J extra).obj x).of.right ≅ ((realChangeFunctor J extra).obj y).of.left) :
    ((generalJoinEvaluate (realChangeFunctor J extra) 1 1).obj (pair J extra x y glue)).of.hom =
      totalState J extra x ≫ glue.hom ≫ totalState J extra y := by
  dsimp only [pair, generalConcat, generalJoinEvaluate, Core.functorToCore]
  rw [single_evaluate, single_evaluate]
  rfl

/-- A comparison of original one-edge paths includes the original witness comparison.
The nerve image alone need not determine this component. -/
def witnessComparison {x y : GeneralChangePath (realChangeFunctor J extra) 1}
    (a : x ⟶ y) : (x.edge 0).obj.of.fiber ⟶
      (J.map (a.edge 0).hom.iso.hom.base.op.toLoc).toFunctor.obj (y.edge 0).obj.of.fiber :=
  VariableNativeRecords.witnessComparison J (a.edge 0).hom

end SHIGURE.ConstrainedChanges.NativeRecordPaths
