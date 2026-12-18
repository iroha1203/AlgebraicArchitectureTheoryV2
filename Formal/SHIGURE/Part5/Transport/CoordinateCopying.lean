import Formal.SHIGURE.Part2.Recovery.SheafLawMaps
import Formal.SHIGURE.Part2.Recovery.SheafStructureIso
import Formal.SHIGURE.Part5.Transport.ModeFixedCopying
import Formal.SHIGURE.Part5.Transport.CoordinateTransport

/-!
# 構成14.4　層の同型による複製実現の座標変更

## Implementation notes

入力の組の同型による像を逆同型に沿う逆像として表すと、関係と指定定義域を
同じ方法で移せる。部分操作の値もこの部分層から元の定義域への射に沿って合成し、
定義域外への拡張を避ける。層構造全体の同型を作ることで、個々のテストの
切断だけからは得られない局所分裂を元の開被覆上で引き継ぐ。
-/

open AlgebraicGeometry CategoryTheory Opposite
open SHIGURE.Copying SHIGURE.SemanticChanges
universe u j h
noncomputable section
namespace SHIGURE.Transport.Exact.CopyingTest

section
variable {X : Scheme.{u}}

/-- 各担体の同型が入力の組の層に誘導する同型。 -/
private def inputIso {S : Type u} {F G : S → ZariskiSheaf X}
    (t : ∀ s, F s ≅ G s) (Γ : List S) : sheafTuple F Γ ≅ sheafTuple G Γ where
  hom := sheafTupleMap (fun s => (t s).hom) Γ
  inv := sheafTupleMap (fun s => (t s).inv) Γ
  hom_inv_id := by
    rw [← sheafTupleMap_comp]
    simp only [Iso.hom_inv_id, sheafTupleMap_id]
  inv_hom_id := by
    rw [← sheafTupleMap_comp]
    simp only [Iso.inv_hom_id, sheafTupleMap_id]

variable {F G H : ZariskiSheaf X} (i : F ≅ G) (P : SheafPredicate F)

/-- 逆同型による逆像として移した述語は元の述語を保存し反映する。 -/
private theorem preimage_cancel :
    P.carrier = ((P.preimage i.inv).preimage i.hom).carrier :=
  congrArg (fun f : F ⟶ F => (P.preimage f).carrier) i.hom_inv_id.symm

/-- 部分層への制限後にも入力の同型が打ち消し合うので、値の比較が可換になる。 -/
private theorem value_square (f : P.toSheaf ⟶ H) :
    f = SheafPredicate.mapAlong i.hom (P := P) (Q := P.preimage i.inv)
        (le_of_eq (preimage_cancel i P)) ≫
      SheafPredicate.mapAlong i.inv (P := P.preimage i.inv) (Q := P) le_rfl ≫ f := by
  have h : SheafPredicate.mapAlong i.hom (P := P) (Q := P.preimage i.inv)
        (le_of_eq (preimage_cancel i P)) ≫
      SheafPredicate.mapAlong i.inv (P := P.preimage i.inv) (Q := P) le_rfl = 𝟙 P.toSheaf := by
    ext U x
    apply Subtype.ext
    exact congrArg (fun m => m.val.app U x.val) i.hom_inv_id
  rw [← Category.assoc, h, Category.id_comp]

variable {S : Signature.{u}} (A : SheafStructure S (Scheme.zariskiTopology.over X))
  (Y : S.SortType → ZariskiSheaf X) (t : ∀ s, A.carrier s ≅ Y s)

/-- 入力を逆同型で戻して全原始宣言を新しい担体に移す。 -/
def change : SheafStructure S (Scheme.zariskiTopology.over X) where
  carrier := Y
  total f := (inputIso t _).inv ≫ A.total f ≫ (t _).hom
  quantity q := (inputIso t _).inv ≫ A.quantity q ≫ (t _).hom
  relation r := (A.relation r).preimage (inputIso t _).inv
  partialDomain p := (A.partialDomain p).preimage (inputIso t _).inv
  partialValue p :=
    SheafPredicate.mapAlong (inputIso t _).inv
      (P := (A.partialDomain p).preimage (inputIso t _).inv) (Q := A.partialDomain p) le_rfl ≫
      A.partialValue p ≫ (t _).hom

/-- 指定した担体の同型を成分とする層構造の同型。 -/
def changeIso : A ≅ change A Y t := by
  refine SheafStructure.isoOfCarrier t ?_ ?_ ?_ ?_ ?_
  · intro f
    exact ((inputIso t (S.totalArity f).inputs).hom_inv_id_assoc (A.total f ≫ (t _).hom)).symm
  · intro q
    exact ((inputIso t (S.quantityArity q).inputs).hom_inv_id_assoc (A.quantity q ≫ (t _).hom)).symm
  · intro r
    exact preimage_cancel (inputIso t _) (A.relation r)
  · intro p
    exact preimage_cancel (inputIso t _) (A.partialDomain p)
  · intro p
    exact value_square (inputIso t _) (A.partialDomain p) (A.partialValue p ≫ (t _).hom)

end

section
variable {X : Scheme.{u}} {T : Theory.{u}} (A : CopyingTheory.Models T X)
  (Y : T.signature.SortType → ZariskiSheaf X) (t : ∀ s, A.obj.carrier s ≅ Y s)

/-- 元の開被覆の各部分で構造同型を制限し、同じモデルによる分裂を得る。 -/
theorem change_split : IsZariskiSplit T (change A.obj Y t) := by
  obtain ⟨C, split⟩ := A.property.1
  refine ⟨C, fun j => ?_⟩
  obtain ⟨M, ⟨e⟩⟩ := split j
  exact ⟨M, ⟨(restrictStructureFunctor T.signature (C.f j)).mapIso
    (changeIso A.obj Y t).symm ≪≫ e⟩⟩

/-- 共役によって局所分裂と全ての必須 Law を引き継ぐ複製モデル。 -/
def model : CopyingTheory.Models T X :=
  ⟨change A.obj Y t, change_split A Y t, fun i =>
    SheafStructure.holdsLaw_of_iso (changeIso A.obj Y t) (T.law i) (A.property.2 i)⟩

/-- 共役を与えた同型を局所分裂モデルの圏に持ち上げる。 -/
def modelIso : A ≅ model A Y t :=
  ObjectProperty.isoMk (zariskiCopyingProperty T X) (changeIso A.obj Y t)

end

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  (r : J ⥤ Base K) (l : ∀ a, Probe.Labels (r.obj a).lang)
  (X : Scheme.{u}) (U : (Over X)ᵒᵖ) {b : J}

/-- 係数層を固定する任意の座標から、複製実現の座標変更を構成する。 -/
def move (A : (models r X).obj (op b))
    (x : Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff) A.obj.carrier) :
    (row r l X U).FixedCoordinates (coefficients r X) b A := by
  let B := model (T := (r.obj b).lang.P.theory) (X := X) A x.Y x.t
  let i := modelIso (T := (r.obj b).lang.P.theory) (X := X) A x.Y x.t
  exact coordinates r l X U (A := A) (B := B) i (funext x.same) x.identity

/-- 再添字づけた各モデルで担体同型を選べば、随伴同値と標準射の比較に使える。 -/
def choices (N : I → ZariskiSheaf X) {a : J} (e : a ≅ b)
    (c : ∀ Z : ((row r l X U).fixedProjection (coefficients r X) N).Fiber a,
      Chart ((r.obj b).lang.embed.val.onSort ∘ (r.obj b).lang.coeff)
        ((row r l X U).renamed (coefficients r X) N e Z).obj.carrier) :
    (row r l X U).Changes (coefficients r X) N e :=
  fun Z => move r l X U (b := b) ((row r l X U).renamed (coefficients r X) N e Z) (c Z)

end SHIGURE.Transport.Exact.CopyingTest
