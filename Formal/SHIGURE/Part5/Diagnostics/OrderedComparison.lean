import Formal.SHIGURE.Part5.Diagnostics.OrderedInput
import Formal.SHIGURE.Part5.Diagnostics.OrderedCompatible
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 構成16.2a　細分から得られる比較射

## Implementation notes

対応する被覆元への包含と reading の射影式を使う。原始値と所属列の形には依存せず、どの段の細分にも適用できる。
-/

open CategoryTheory SHIGURE.DeclarationContext
universe u v w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {B : Type z} (r : S → R) (b : S → B)

variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder F.Index] [Finite F.Index] (refs : S → Set (Declaration P))
  {R' B' : Type*} (s : S → R') (c : S → B')
  (a : F.Index → C.Index) (ha : Monotone a) (sub : ∀ j, F.piece j ≤ C.piece (a j))
  (ρ : Set.range (raw D r b) → Set.range (raw D s c))
  (hq : read D s c = ρ ∘ read D r b)

omit [LinearOrder C.Index] [Finite C.Index] [LinearOrder F.Index] [Finite F.Index] in
/-- 構成16.2a の頂点支持条件。包含によって同じ Source の宣言支持を運ぶ。 -/
theorem maps_vertex (h : ∀ j, F.piece j ≤ C.piece (a j)) (e : read D s c = ρ ∘ read D r b)
    (j : F.Index) : Set.MapsTo ρ (vertices D r b F refs j) (vertices D s c C refs (a j)) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (mem_vertices D r b F refs j t).mp ht
  exact (mem_vertices D s c C refs (a j) _).mpr ⟨x, le_trans hx (h j), congrFun e x⟩

variable [Finite S] [Finite L]

include ha sub hq in
/-- 構成16.2a の全ての非退化セルの支持条件。命題16.2 の交差生成の判定を使う。 -/
theorem maps_support :
    (Ordered.map a).MapsSupport ρ (input D r b F refs).support (input D s c C refs).support := by
  rw [input_support, input_support, (Ordered.map_compatible ha).generated_iff]
  exact maps_vertex D r b C F refs s c a ρ sub hq

/-- 構成16.2a の細分に伴うコチェイン写像。命題16.2 を実際のセルと reading に適用する。 -/
def compare (Λ : Type*) [CommRing Λ] :
    (input D s c C refs).complex Λ ⟶ (input D r b F refs).complex Λ :=
  Input.comparison _ _ Λ (Ordered.map a) ρ hq (Ordered.map_compatible ha)
    (maps_support D r b C F refs s c a ha sub ρ hq)

end SHIGURE.Diagnostic.Refinement
