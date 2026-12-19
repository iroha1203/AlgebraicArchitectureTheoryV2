import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialFixedSquare

/-!
# 構成14.10b　指定部分の線形同定を含む関手の一致

## Implementation notes

指定された各成分の比較から、線形な同定を備えた解の等号を得る。
射については固定対象側が離散的なので実際の解における比較を照合する。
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
variable (D : Piece (b ⋙ paths j ⋙ O))

/-- 観測付き図式における固定同定の全成分を照合する外延性。 -/
theorem piece_ext {A : Type*} [Groupoid A] {N : K ⥤ Carrier X}
    {F : A ⥤ Core (Piece N)} {B : Core (Piece N)}
    {x y : EndpointFiber F B} (h : x.fst = y.fst)
    (c : ∀ z, HEq (x.iso.hom.iso.hom.val.left.app z) (y.iso.hom.iso.hom.val.left.app z)) :
    x = y := by
  apply end_ext h
  obtain ⟨x,⟨⟨⟩⟩,l⟩ := x
  obtain ⟨y,⟨⟨⟩⟩,r⟩ := y
  change x = y at h
  subst y
  apply heq_of_eq
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact NatTrans.ext (funext fun z => eq_of_heq (c z))

/-- 固定同定を保つ比較の外延性。 -/
theorem fixed_ext {A B : Type*} [Groupoid A] [Category B] {F : A ⥤ B} {b : B}
    {x y z t : EndpointFiber F b} (hx : x = z) (hy : y = t)
    {g : x ⟶ y} {h : z ⟶ t} (e : HEq g.fst h.fst) : HEq g h := by
  subst z t
  exact heq_of_eq (CategoryTheory.Limits.CategoricalPullback.hom_ext
    (eq_of_heq e) (Subsingleton.elim _ _))

/-- 追加した線形同定を含む解そのものの一致。 -/
theorem fixed_objects (x : WithFixed d e p a (b ⋙ paths j) s D) :
    (fixedAcross j f η d e r hr p a b s D).obj x =
      (fixedDown j f η d e r hr p a b s D).obj x :=
  piece_ext (fixed_first j f η d e r hr p a b s D x)
    (fixed_identification j f η d e r hr p a b s D x)

/-- 構成14.10b の多項式方式で指定部分を固定したときの交換式。 -/
theorem fixed_interchange :
    fixedAcross j f η d e r hr p a b s D = fixedDown j f η d e r hr p a b s D :=
  functor_ext (fixed_objects j f η d e r hr p a b s D) fun {x y} c =>
    fixed_ext (fixed_objects j f η d e r hr p a b s D x)
      (fixed_objects j f η d e r hr p a b s D y) (fixed_arrows j f η d e r hr p a b s D c)

end SHIGURE.Transport.Execution.Marked.Poly
