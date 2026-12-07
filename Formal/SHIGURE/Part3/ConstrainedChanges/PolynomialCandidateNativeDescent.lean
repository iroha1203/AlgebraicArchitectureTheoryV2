import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeDescentCore

/-! # Descent recovery on every original execution path

Lift the original generator recovery through the free path category and its
named-relation quotient, retaining the same whole endpoint counits.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialRealizations

/-- The free path action lifts the original generator Formula with the same actual endpoint components. -/
def nativePathsRecoveryOfFormula {Y : Scheme.{u}}
    {C : Type*} [Category* C] {V : Type*} [Quiver V]
    (F : V ⥤q C) (G : V ⥤q TotalCategory (sheafPolynomialDiagramSemantics Y))
    (L : C ⥤ TotalCategory (sheafPolynomialDiagramSemantics Y))
    (α : ∀ a, L.obj (F.obj a) ≅ G.obj a)
    (naturality : ∀ {a b : V} (f : a ⟶ b),
      nativeWholeRecoveryFormula (L.map (F.map f)) (G.map f) (α a) (α b)) :
    Paths.lift F ⋙ L ≅ Paths.lift G :=
  Paths.liftNatIso (F := Paths.lift F ⋙ L) (G := Paths.lift G) α (fun {a b} f => by
    simpa only [nativeWholeRecoveryFormula, Functor.comp_map, Paths.lift_toPath] using naturality f)

namespace PolynomialCandidateLocalDiagram
variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {X : Scheme.{u}} {cover : FppfCover.{u,v} X} (D : PolynomialCandidateLocalDiagram P cover)

/-- The recovering isomorphism holds on every path, not just the finite generators. -/
def nativePathRecovery (law : D.Laws) (r : cover.I₀) :
    D.descendedPaths law ⋙ nativePolynomialPullback (cover.f r) ≅ D.localPaths r :=
  nativePathsRecoveryOfFormula (Y := cover.X r)
    (D.descendedEdges law) (D.localEdges r) (nativePolynomialPullback (cover.f r))
    (D.nativeVertexRecovery r) (fun {a b} f => D.nativeGeneratorRecovery law ⟨a, b, f⟩ r)

/-- Each original local named relation reflects globally using its original theory typing and actual C2 counits. -/
theorem descendedPaths_respectsRelations (law : D.Laws) :
    P.shape.RespectsRelations (D.descendedPaths law) := by
  intro relation
  apply nativePolynomialTotalHom_eq_of_fppf cover (D.descendedPaths_relation_base law relation)
  intro r
  let α := D.nativePathRecovery law r
  apply (cancel_mono (α.hom.app (P.shape.target relation))).1
  calc
    _ = α.hom.app (P.shape.source relation) ≫ (D.localPaths r).map (P.shape.left relation) :=
      α.hom.naturality _
    _ = α.hom.app (P.shape.source relation) ≫ (D.localPaths r).map (P.shape.right relation) := by
      rw [law.relation r relation]
    _ = _ := (α.hom.naturality _).symm

/-- The original finite data generates an actual functor on its original full path quotient. -/
def descendedDiagram (law : D.Laws) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X) :=
  P.shape.descend (D.descendedPaths law) (D.descendedPaths_respectsRelations law)

/-- The independently supplied local action descends to the same original full path quotient. -/
def localDiagram (law : D.Laws) (r : cover.I₀) :
    P.shape.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics (cover.X r)) :=
  P.shape.descend (D.localPaths r) (law.relation r)

/-- Every original path is recovered literally by the generated Execution functor. -/
theorem descendedDiagram_map_path (law : D.Laws) {a b : P.shape.Vertex} (p : Quiver.Path a b) :
    (D.descendedDiagram law).map ((Quotient.functor P.shape.NamedRelation).map p) =
      (D.descendedPaths law).map p :=
  P.shape.descend_map_path (D.descendedPaths law) (D.descendedPaths_respectsRelations law) p

/-- Whole local recovery includes all quotient arrows and both inverse vertex maps. -/
def nativeDiagramRecovery (law : D.Laws) (r : cover.I₀) :
    D.descendedDiagram law ⋙ nativePolynomialPullback (cover.f r) ≅ D.localDiagram law r :=
  Quotient.natIsoLift P.shape.NamedRelation (D.nativePathRecovery law r)

/-- Execution recovery retains the original full vertex comparison in its forward direction. -/
theorem nativeDiagramRecovery_hom_app (law : D.Laws) (r : cover.I₀) (a : P.shape.Vertex) :
    (D.nativeDiagramRecovery law r).hom.app ((Quotient.functor P.shape.NamedRelation).obj a) =
      (D.nativeVertexRecovery r a).hom := rfl

/-- Execution recovery retains the original inverse of the whole vertex comparison. -/
theorem nativeDiagramRecovery_inv_app (law : D.Laws) (r : cover.I₀) (a : P.shape.Vertex) :
    (D.nativeDiagramRecovery law r).inv.app ((Quotient.functor P.shape.NamedRelation).obj a) =
      (D.nativeVertexRecovery r a).inv := rfl

end PolynomialCandidateLocalDiagram
end SHIGURE.ConstrainedChanges
