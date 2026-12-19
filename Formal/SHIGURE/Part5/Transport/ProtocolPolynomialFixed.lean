import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialPiece
import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialSolutions

/-!
# 構成14.10b　固定部分の比較

## Implementation notes

解の固定端と独立に部分図式の側を指定する。
設定14.9(2) の端点同定を指定された経路へ制限し、全ての線形比較に対する自然性を得る。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] {O : Paths V ⥤ Carrier X}
    {P : Carrier X ⥤ Type u} {Q : Carrier Y ⥤ Type u}
open Carrier
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable (j : L ⥤q V) (f : Y ⟶ X) (η : P ⟶ pull f ⋙ Q)
    (d : Bounds V) (e : Probe O P) (r : ∀ i : e.J, Set (Q.obj ((pull f).obj (O.obj i.val))))
    (hr : ∀ i : e.J, Set.MapsTo (η.app (O.obj i.val)) (e.region i) (r i))
    (p : EndpointChoice) (a : ModelGroupoid (Model d O))
variable {K : Type w} [Category.{z} K] (b : K ⥤ Paths L) (i : K ⥤ Paths V) (s : EndpointChoice)

/-- 許容記録の一方の端を指定した部分で読む。 -/
def diagram (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :
    Admitted d O P ⥤ Core (Piece (i ⋙ O)) :=
  meaning d O P ⋙ s.functor _ ⋙ (Piece.take d O i).core

/-- 選択した部分を取る操作と辺の忘却の比較。 -/
def diagramIso (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) :
    (reading j d O P).admitted ⋙ diagram (d.keep j) b s (paths j ⋙ O) P ≅
      diagram d (b ⋙ paths j) s O P ⋙ 𝟭 _ :=
  CategoryTheory.Functor.isoWhiskerRight
    ((reading j d O P).endpoint (selectModel j d O) (endpoints j d O P) s)
    (Piece.take (d.keep j) (paths j ⋙ O) b).core

/-- 指定部分への射影と係数変更で得る対象の同定。 -/
def pieceId (O : Paths V ⥤ Carrier X) (x : Core (Model d O)) :
    ((pullModel f d O).core ⋙ (Piece.take d (O ⋙ pull f) i).core).obj x ≅
      ((Piece.take d O i).core ⋙ (Piece.change f (i ⋙ O)).core).obj x :=
  Iso.refl _

/-- 線形比較の指定された各成分の一致。 -/
theorem piece_map (O : Paths V ⥤ Carrier X) {x y : Core (Model d O)} (h : x ⟶ y) :
    ((pullModel f d O).core ⋙ (Piece.take d (O ⋙ pull f) i).core).map h =
      ((Piece.take d O i).core ⋙ (Piece.change f (i ⋙ O)).core).map h := by
  apply Core.hom_ext
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact NatTrans.ext (funext fun _ => rfl)

/-- 部分の同定を全ての線形比較で運ぶ。 -/
theorem piece_natural (O : Paths V ⥤ Carrier X) {x y : Core (Model d O)} (h : x ⟶ y) :
    ((pullModel f d O).core ⋙ (Piece.take d (O ⋙ pull f) i).core).map h ≫
      (pieceId f d i O y).hom =
    (pieceId f d i O x).hom ≫ ((Piece.take d O i).core ⋙ (Piece.change f (i ⋙ O)).core).map h := by
  simp only [pieceId, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact piece_map f d i O h

/-- 線形同型の制限と係数変更を意味圏で比較する。 -/
def pieceIso (O : Paths V ⥤ Carrier X) :
    (pullModel f d O).core ⋙ (Piece.take d (O ⋙ pull f) i).core ≅
      (Piece.take d O i).core ⋙ (Piece.change f (i ⋙ O)).core :=
  NatIso.ofComponents (pieceId f d i O) (fun h => piece_natural f d i O h)

/-- 指定部分を係数変更するときの比較。 -/
def baseDiagramIso (O : Paths V ⥤ Carrier X) :
    (baseReading f η d O).admitted ⋙ diagram d i s (O ⋙ pull f) Q ≅
      diagram d i s O P ⋙ (Piece.change f (i ⋙ O)).core :=
  CategoryTheory.Functor.isoWhiskerRight
    ((baseReading f η d O).endpoint (pullModel f d O) (baseEndpoints f η d O) s)
    (Piece.take d (O ⋙ pull f) i).core ≪≫
    CategoryTheory.Functor.isoWhiskerLeft (meaning d O P ⋙ s.functor _) (pieceIso f d i O)

/-- 固定部分の同定を追加した許容記録。 -/
abbrev Fixed (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) (D : Piece (i ⋙ O)) :=
  EndpointFiber (diagram d i s O P) ⟨D⟩

/-- 指定部分の線形な同定を付けた記録の制限。 -/
def fixed (O : Paths V ⥤ Carrier X) (P : Carrier X ⥤ Type u) (D : Piece (b ⋙ paths j ⋙ O)) :
    Fixed d (b ⋙ paths j) s O P D ⥤ Fixed (d.keep j) b s (paths j ⋙ O) P D :=
  endpointFiberMap (reading j d O P).admitted (𝟭 _) (diagramIso j d b s O P)
    ⟨D⟩ _ (Iso.refl _)

/-- 指定部分の線形な同定を付けた記録の係数変更。 -/
def baseFixed (O : Paths V ⥤ Carrier X) (D : Piece (i ⋙ O)) :
    Fixed d i s O P D ⥤ Fixed d i s (O ⋙ pull f) Q ((Piece.change f (i ⋙ O)).obj D) :=
  endpointFiberMap (baseReading f η d O).admitted (Piece.change f (i ⋙ O)).core
    (baseDiagramIso f η d i s O) ⟨D⟩ _ (Iso.refl _)

end SHIGURE.Transport.Execution.Marked.Poly
