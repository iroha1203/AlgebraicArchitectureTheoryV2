import Formal.SHIGURE.Part5.Diagnostics.OrderedThree
import Formal.SHIGURE.Part5.Diagnostics.OrderedSupport

/-!
# 構成16.2a　二段階の reading と診断複体の比較

## Implementation notes

細側の所属列に粗側の所属列も含める。各段で同じ Source による支持を回収し、所属成分の第一射影で比較する。
-/

open CategoryTheory SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {S L : Type w} [Finite S] [Finite L] {W : L → Type x} (D : ReadingData S L W)
  {R : Type y} {R' : Type z} (r : S → R) (p : R → R')
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (C F : DeclarationCover U) [LinearOrder C.Index] [Finite C.Index]
  [LinearOrder F.Index] [Finite F.Index] (refs : S → Set (Declaration P))

omit [Finite S] [Finite L] [LinearOrder C.Index] [Finite C.Index] [LinearOrder F.Index]
  [Finite F.Index] in
/-- 構成16.2a の二つの頂点支持の逆像。原始観測の射影に単射性は不要。 -/
theorem preimage_pair (i : C.Index) (j : F.Index) :
    let b := fun x => (bits C refs x, bits F refs x)
    let qc := read D (p ∘ r) (bits C refs)
    let qf := read D r b
    qc ⁻¹' (qc '' readable C refs i) = readable C refs i ∧
    qf ⁻¹' (qf '' readable F refs j) = readable F refs j :=
  ⟨preimage_vertex D (p ∘ r) _ C refs id (fun _ => rfl) i,
    preimage_vertex D r _ F refs Prod.snd (fun _ => rfl) j⟩

/-- 構成16.2a の粗細両方で、定義16.1 の宣言交差上の支持を復元する。 -/
theorem support_pair :
    let b := fun x => (bits C refs x, bits F refs x)
    (input D (p ∘ r) (bits C refs) C refs).support =
        (diagram C).support refs (read D (p ∘ r) (bits C refs)) ∧
    (input D r b F refs).support = (diagram F).support refs (read D r b) :=
  ⟨input_support_eq D (p ∘ r) _ C refs id (fun _ => rfl),
    input_support_eq D r _ F refs Prod.snd (fun _ => rfl)⟩

/-- 構成16.2a の有限被覆と弱単調な細分から得る命題16.2 のコチェイン写像。 -/
def comparePair (a : F.Index → C.Index) (ha : Monotone a)
    (sub : ∀ j, F.piece j ≤ C.piece (a j)) (Λ : Type*) [CommRing Λ] :
    (input D (p ∘ r) (bits C refs) C refs).complex Λ ⟶
      (input D r (fun x => (bits C refs x, bits F refs x)) F refs).complex Λ :=
  let b := fun x => (bits C refs x, bits F refs x)
  compare D r b C F refs (p ∘ r) (bits C refs) a ha sub (project D r b p Prod.fst)
    (read_project D r b p Prod.fst) Λ

/-- 構成16.2a の二段階比較で使った原始観測と所属列の射影式。 -/
theorem comparePair_eq (a : F.Index → C.Index) (ha : Monotone a)
    (sub : ∀ j, F.piece j ≤ C.piece (a j)) (Λ : Type*) [CommRing Λ] :
    let b := fun x => (bits C refs x, bits F refs x)
    comparePair D r p C F refs a ha sub Λ =
      compare D r b C F refs (p ∘ r) (bits C refs) a ha sub (project D r b p Prod.fst)
        (read_project D r b p Prod.fst) Λ := rfl

end SHIGURE.Diagnostic.Refinement
