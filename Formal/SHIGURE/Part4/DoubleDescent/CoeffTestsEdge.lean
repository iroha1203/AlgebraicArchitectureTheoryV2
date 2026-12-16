import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveData

/-! # Coefficient edges with both endpoints identified in Theorem 10.6

## Implementation notes

At each test index choose a map to the original overlap. Its composites
with the projections are specified separately so that consecutive edges
can share a middle vertex. Use the pseudofunctor comparisons of Part II
to identify each composite with the chosen endpoint.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w c d e l
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)
  {J : Type w} (V : J → C)

/-- Pull the selected family of vertices back along the given maps. -/
def vertices (i : J → ι) (p : ∀ k, V k ⟶ U (i k)) : Charts F U ⥤ Charts F V :=
  Functor.pi' fun k => Pi.eval (fun x => F.obj (.mk (op (U x)))) (i k) ⋙
    (F.map (p k).op.toLoc).toFunctor

variable (i j : J → ι) (g : ∀ k, V k ⟶ pullback (f (i k)) (f (j k)))
  (p : ∀ k, V k ⟶ U (i k)) (q : ∀ k, V k ⟶ U (j k))
  (hp : ∀ k, g k ≫ pullback.fst _ _ = p k) (hq : ∀ k, g k ≫ pullback.snd _ _ = q k)

/-- The two endpoint identifications on a family of coefficient edges. -/
def testEdge : Transition.Edge (source F f) (target F f)
    (vertices F V i p) (vertices F V j q) where
  restrict := Functor.pi' fun k =>
    Pi.eval (fun x : ι × ι => F.obj (.mk (op (pullback (f x.1) (f x.2))))) (i k, j k) ⋙
      (F.map (g k).op.toLoc).toFunctor
  comparison := ⟨NatIso.pi' fun k =>
      Functor.isoWhiskerLeft (Pi.eval (fun x => F.obj (.mk (op (U x)))) (i k))
        (Cat.Hom.toNatIso (F.mapComp' (pullback.fst (f (i k)) (f (j k))).op.toLoc
          (g k).op.toLoc (p k).op.toLoc (congrArg (fun m => m.op.toLoc) (hp k)))),
    NatIso.pi' fun k =>
      Functor.isoWhiskerLeft (Pi.eval (fun x => F.obj (.mk (op (U x)))) (j k))
        (Cat.Hom.toNatIso (F.mapComp' (pullback.snd (f (i k)) (f (j k))).op.toLoc
          (g k).op.toLoc (q k).op.toLoc (congrArg (fun m => m.op.toLoc) (hq k))))⟩

/-- On every test, the edge is the original pullback of the transition. -/
theorem testEdge_pull (A : Raw F f) (k : J) :
    ((testEdge F f V i j g p q hp hq).pull A).hom k =
      pullHom (edge A (i k) (j k)).hom (g k) (p k) (q k) (hp k) (hq k) := rfl

end SHIGURE.CoeffPairs.Nerve
