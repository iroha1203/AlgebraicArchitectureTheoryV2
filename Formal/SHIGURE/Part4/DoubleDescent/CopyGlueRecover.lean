import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueCompare

/-!
# Splitting on a chart where every transition table is fixed

## Implementation notes

The chosen point need not belong to the new base. Equality with its tables
suffices because evaluation detects every map of constant sheaves, including
on a disconnected scheme. Finiteness only enters when finding these charts.
-/

noncomputable section
namespace SHIGURE.CopyGlue
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

/-- A change of frame with constant table takes one assignment of labels
to the other, so the induced maps into the common sheaf agree. -/
private theorem agree_maps {X Y Z : Type u} {H : ZariskiSheaf S}
    (g : T ⟶ S) (x : S) (a : X → Y) (b : X → Z)
    (p : constantCarrier S Y ⟶ H) (q : constantCarrier S Z ⟶ H)
    (r : H ⟶ constantCarrier S Y) (e : r ≫ p = 𝟙 H)
    (fixed : ∀ t : T, ConstSplit.read (q ≫ r) (g t) = ConstSplit.read (q ≫ r) x)
    (comm : ∀ z, ConstSplit.read (q ≫ r) x (b z) = a z) :
    constantCarrierMap T a ≫ (Scheme.zariskiTopology.overMapPullback (Type u) g).map p =
    constantCarrierMap T b ≫ (Scheme.zariskiTopology.overMapPullback (Type u) g).map q := by
  have h : constantCarrierMap T a = constantCarrierMap T b ≫ ConstSplit.pull g (q ≫ r) := by
    apply ConstSplit.ext
    intro t
    rw [ConstSplit.read_comp, ConstSplit.read_constant, ConstSplit.read_constant,
      ConstSplit.read_pull, fixed t]
    exact funext fun z => (comm z).symm
  rw [h, Category.assoc]
  exact congrArg (constantCarrierMap T b ≫ ·)
    (((Scheme.zariskiTopology.overMapPullback (Type u) g).map_comp (q ≫ r) p).symm.trans
      (by rw [Category.assoc, e, Category.comp_id]))

variable (D : Frames K A) (x : S) (g : T ⟶ S)

/-- The transition between two chosen splittings on an actual shared sort. -/
def table (i j : K.Index) (s : P.signature.SortType)
    (hi : Declaration.sort s ∈ (K.piece i).declarations)
    (hj : Declaration.sort s ∈ (K.piece j).declarations) :
    constantCarrier S ((D.model j).obj.carrier s) ⟶ constantCarrier S ((D.model i).obj.carrier s) :=
  (D.chart j).hom.onSort ⟨s, hj⟩ ≫ (D.chart i).inv.onSort ⟨s, hi⟩

/-- Recover a single native model for the entire restricted sheaf structure
on every coefficient chart on which the transition tables agree with those at the point. -/
theorem recover (fixed : ∀ i j s hi hj (t : T),
    ConstSplit.read (table D i j s hi hj) (g t) = ConstSplit.read (table D i j s hi hj) x) :
    Nonempty (copied T (modelAt D x) ≅ restrictStructure g (realize A)) := by
  refine assembleIso K (comparePiece D x g) ?_
  intro i j s hi hj
  rw [comparePiece_onSort, comparePiece_onSort]
  refine agree_maps g x _ _ _ _ ((D.chart i).inv.onSort ⟨s, hi⟩)
    (congrFun (congrArg SheafStructure.Hom.onSort (D.chart i).inv_hom_id) ⟨s, hi⟩)
    (fixed i j s hi hj) ?_
  intro z
  let a := overlapLeft K.piece i j
  let b := overlapRight K.piece i j
  have hs : Declaration.sort s ∈ (inter (K.piece i) (K.piece j)).declarations := ⟨hi, hj⟩
  exact (step_component D x a b ⟨s, hs⟩ (arrow K (datum D x) j s hj z)).symm.trans
    (component_arrow K (datum D x) a b s hs z)

end SHIGURE.CopyGlue
