import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Identity state components and frames on the shared fixed signature -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram

open PolynomialDiagramSchema
variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- A generator acts on a shared source sort with the identical target label. -/
structure SharedState (D : DiagramSignature) where
  edge : Fin D.edgeCount
  fixed : D.fixedSort (D.source edge)
  same : D.target edge = D.source edge

namespace SharedState
variable (a : SharedState D)

/-- Generate the coordinate equation making the named state component the identity under the
recorded agreement of its source and target sorts. -/
def equation (j : Fin (D.rank (D.target a.edge))) : ScalarEquation D k :=
  ⟨_, .edge a.edge (fun l => .variable l) j, .variable (Fin.cast (congrArg D.rank a.same) j)⟩

/-- Pointwise identity of the actual named state component. -/
def Holds (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.source a.edge)) → T)
    (j : Fin (D.rank (D.target a.edge))),
    (A.edge a.edge).run x j = x (Fin.cast (congrArg D.rank a.same) j)

/-- All coordinate equations hold exactly when the named state component acts identically on each
test algebra. -/
theorem equations_iff (c : k →+* R) (A : SemanticData D R) :
    (∀ j, (a.equation j).Holds c A) ↔ a.Holds A :=
  ⟨fun h T _ _ x j => h j T x, fun h j T _ _ x => h T x j⟩

/-- Reflect the shared state identity along a semantic comparison using the identity comparison
maps on the fixed source and target sorts. -/
theorem reflect {A B : SemanticData D R} (g : SemanticComparison A B) (h : a.Holds B) : a.Holds A := by
  intro T _ _ x j
  have comm := g.edge a.edge x
  rw [g.fixedSort (D.source a.edge) a.fixed,
    g.fixedSort (D.target a.edge) (a.same.symm ▸ a.fixed)] at comm
  exact (congrFun comm j).trans (h T x j)
end SharedState

/-- A frame on a shared fixed sort, including frames at isolated fixed vertices. -/
abbrev SharedFrame (D : DiagramSignature) := {a : Fin D.fixedCount // D.fixedSort (D.fixedCarrier a)}

namespace SharedFrame
variable (a : SharedFrame D)

/-- Generate the equation equating one output coordinate of the shared frame to the same input
coordinate. -/
def equation (j : Fin (D.rank (D.fixedCarrier a.val))) : ScalarEquation D k :=
  ⟨_, .frame a.val (fun l => .variable l) j, .variable j⟩

/-- The shared frame acts identically on every vector over every test algebra. -/
def Holds (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.fixedCarrier a.val)) → T),
    (A.frame a.val).run x = x

/-- The shared-frame identity is equivalent to all the coordinate equations of the frame. -/
theorem equations_iff (c : k →+* R) (A : SemanticData D R) :
    (∀ j, (a.equation j).Holds c A) ↔ a.Holds A :=
  ⟨fun h T _ _ x => funext fun j => h j T x, fun h j T _ _ x => congrFun (h T x) j⟩

/-- Reflect the shared-frame identity along a semantic comparison whose carrier map on the fixed
sort is the identity. -/
theorem reflect {A B : SemanticData D R} (g : SemanticComparison A B) (h : a.Holds B) :
    a.Holds A := by
  intro T _ _ x
  have comm := g.frame a.val x
  rw [g.fixedSort _ a.property] at comm
  exact comm.symm.trans (h T x)

/-- Both directions of a candidate frame on a shared carrier act identically. -/
theorem inverse_id (A : SemanticData D R) (forward : a.Holds A)
    (inverse : ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.fixedCarrier a.val)) → T),
      (A.frame a.val).run ((A.frameInverse a.val).run x) = x)
    (T : Type u) [CommRing T] [Algebra R T] (x : Fin (D.rank (D.fixedCarrier a.val)) → T) :
    (A.frameInverse a.val).run x = x :=
  (forward T ((A.frameInverse a.val).run x)).symm.trans (inverse T x)
end SharedFrame

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram
