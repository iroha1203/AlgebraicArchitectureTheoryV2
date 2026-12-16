import Formal.SHIGURE.Part4.DoubleDescent.TensorAxisRestriction

/-! # Flat pullback of a tensor declaration transition of Definition 10.4 -/

noncomputable section
namespace SHIGURE.TensorAxis
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
  DeclarationContext.Selected DeclFields TensorDecl TensorBridge DomainCover
universe u v w t a b c d
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  (K : DeclarationCover U)

/-- The linear transition on a common original carrier. -/
def edge (A : (retainedContext S P).Raw K) (i j : K.Index) (s : P.signature.SortType)
    (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    TensorDomains.carrier (A.obj j).obj ⟨s,hj⟩ ⟶ TensorDomains.carrier (A.obj i).obj ⟨s,hi⟩ :=
  (A.iso.hom (i,j)).hom.hom.onSort (.inl ⟨s,hi,hj⟩)

variable (f : T ⟶ S) [Flat f]

/-- Pull back all local tensor models, retaining their domain submodules. -/
def baseCharts : (retainedContext S P).Charts K ⥤ (retainedContext T P).Charts K :=
  Functor.pi fun i => pull (signature (K.piece i)) f

/-- The same pullback on declaration intersections. -/
def basePairs : (retainedContext S P).Overlaps K ⥤ (retainedContext T P).Overlaps K :=
  Functor.pi fun z => pull (signature (WholeContext.Presentation.intersection K z)) f

/-- Apply the standard exchange at both ends of the declaration transition. -/
def baseChange : Transition.Change
    ((retainedContext S P).source K) ((retainedContext S P).target K)
    ((retainedContext T P).source K) ((retainedContext T P).target K)
    (baseCharts K f) (basePairs K f) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Whole S (K.piece i)) z.2)
      (exchange f ((Inclusion.Native.meets P).right (K.piece z.1) (K.piece z.2))).symm,
    NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Whole S (K.piece i)) z.1)
      (exchange f ((Inclusion.Native.meets P).left (K.piece z.1) (K.piece z.2))).symm⟩

/-- The underlying carrier maps are the module pullbacks. -/
theorem baseChange_map_sort {A B : (retainedContext S P).Raw K} (m : A ⟶ B)
    (i : K.Index) (s : SortName (K.piece i)) :
    (((baseChange K f).apply.map m).app i).hom.hom.onSort (.inl s) =
      (Scheme.Modules.pullback f).map ((m.app i).hom.hom.onSort (.inl s)) := rfl

end SHIGURE.TensorAxis
