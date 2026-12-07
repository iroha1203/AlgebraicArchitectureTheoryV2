import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionCoefficientFamily

/-! # Transport of diagram naturality through explicit readouts

The square uses the original endpoint types and their category instances.
Assembling the natural isomorphism directly in the original total categories
repeatedly reduced their dependent hom types while matching the four arrows.
This helper first aligns the two endpoint families by explicit equalities and
then uses the arrow readouts in an abstract category. The caller proves the
readout and the square using its native functors and original models.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory

/-- Transfer a square along the displayed object equalities and the four
heterogeneous arrow readouts. Compose only after the endpoints are aligned. -/
theorem diagramSquare_of_heq {A : Type*} [CategoryStruct A]
    {x y z w x' y' z' w' : A}
    (top : x ⟶ y) (right : y ⟶ w) (left : x ⟶ z) (bottom : z ⟶ w)
    (top' : x' ⟶ y') (right' : y' ⟶ w') (left' : x' ⟶ z') (bottom' : z' ⟶ w')
    (hx : x = x') (hy : y = y') (hz : z = z') (hw : w = w')
    (ht : HEq top top') (hr : HEq right right')
    (hl : HEq left left') (hb : HEq bottom bottom')
    (square : top' ≫ right' = left' ≫ bottom') :
    top ≫ right = left ≫ bottom := by
  cases hx
  cases hy
  cases hz
  cases hw
  exact (congrArg₂ (fun f g => f ≫ g) (eq_of_heq ht) (eq_of_heq hr)).trans
    (square.trans (congrArg₂ (fun f g => f ≫ g) (eq_of_heq hl) (eq_of_heq hb)).symm)

/-- The two record maps and their coefficient comparison at each vertex
share the same fixed source and target types. -/
structure CoreDiagramCoefficientSquare (C J B : Type*) [Category* C] [Category* B] where
  sourceObj : C → J → B
  targetObj : C → J → B
  top : ∀ x y, (x ⟶ y) → ∀ v, sourceObj x v ⟶ sourceObj y v
  bottom : ∀ x y, (x ⟶ y) → ∀ v, targetObj x v ⟶ targetObj y v
  side : ∀ x v, sourceObj x v ⟶ targetObj x v

/-- This named proposition fixes the category dictionaries of the same
square data before the original record functors are substituted. -/
def CoreDiagramCoefficientSquare.Commutes {C J B : Type*} [Category* C] [Category* B]
    (square : CoreDiagramCoefficientSquare C J B) : Prop :=
  ∀ x y (f : x ⟶ y) v,
    square.top x y f v ≫ square.side y v = square.side x v ≫ square.bottom x y f v

/-- The actual category maps have the named square's vertex and arrow readouts. -/
structure CoreDiagramCoefficientReadouts {C D J A B : Type*}
    [Category* C] [Category* D] [Category* J] [Category* A] [Category* B]
    (K : C ⥤ D) (F : C ⥤ Core (J ⥤ A)) (G : D ⥤ Core (J ⥤ B)) (H : A ⥤ B)
    (e : ∀ x, (G.obj (K.obj x)).of ≅ (F.obj x).of ⋙ H)
    (square : CoreDiagramCoefficientSquare C J B) : Prop where
  source : ∀ x v, ((G.obj (K.obj x)).of).obj v = square.sourceObj x v
  target : ∀ x v, H.obj (((F.obj x).of).obj v) = square.targetObj x v
  topReadout : ∀ x y (f : x ⟶ y) (v : J),
    HEq ((G.map (K.map f)).iso.hom.app v) (square.top x y f v)
  bottomReadout : ∀ x y (f : x ⟶ y) (v : J),
    HEq (H.map ((F.map f).iso.hom.app v)) (square.bottom x y f v)
  sideReadout : ∀ x v, HEq ((e x).hom.app v) (square.side x v)

/-- Assemble the actual record isomorphism from a square written directly
on its original models, with explicit heterogeneous map readouts. -/
def coreDiagramCoefficientRecordIso {C D J A B : Type*}
    [Category* C] [Category* D] [Category* J] [Category* A] [Category* B]
    (K : C ⥤ D) (F : C ⥤ Core (J ⥤ A)) (G : D ⥤ Core (J ⥤ B)) (H : A ⥤ B)
    (e : ∀ x, (G.obj (K.obj x)).of ≅ (F.obj x).of ⋙ H)
    (square : CoreDiagramCoefficientSquare C J B)
    (readouts : CoreDiagramCoefficientReadouts K F G H e square)
    (commutes : square.Commutes) :
    K ⋙ G ≅ F ⋙ diagramMeaningTransport J H :=
  NatIso.ofComponents (fun x => Core.isoMk (e x))
    (fun {x y} f => Core.hom_ext (NatTrans.ext (funext fun v =>
      diagramSquare_of_heq
        ((G.map (K.map f)).iso.hom.app v) ((e y).hom.app v) ((e x).hom.app v)
        (H.map ((F.map f).iso.hom.app v))
        (square.top x y f v) (square.side y v) (square.side x v) (square.bottom x y f v)
        (readouts.source x v) (readouts.source y v) (readouts.target x v) (readouts.target y v)
        (readouts.topReadout x y f v) (readouts.sideReadout y v) (readouts.sideReadout x v) (readouts.bottomReadout x y f v)
        (commutes x y f v))))

end SHIGURE.ConstrainedChanges
end
