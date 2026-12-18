import Formal.SHIGURE.Part5.Transport.GlobalAgreement

/-!
# 定理14.5　値対象全体で可換な強い持ち上げと随伴同値

## Implementation notes

実際の固定係数上の標準輸送に値表示の移動を施す。テストの指定は変更せず、
観測のための値対象との可換条件だけを強めた圏の全ての後続射を扱う。
-/

open CategoryTheory Opposite
universe u v w j h c d z
noncomputable section
namespace SHIGURE.Transport.Exact.Row.Match

variable {I : Type u} {K : I → Type u} {J : Type j} [Category.{h} J]
  {r : J ⥤ Base K} {M : Jᵒᵖ ⥤ Cat.{w,v}} {T : Type z}
  {C : Type c} [Category.{d} C]
  {F : T → C ⥤ Type u} {D : T → Row r M} {G : Carrier M (I → C)}
  (A : Match F D G) (t : T) (N : I → C)
  (O : J ⥤ Tested I F) (s : O ⋙ Tested.probe I F t = specified r N)

/-- 層全体で同じ写像を指定する実現から、許可された理論を取り出す。 -/
abbrev projection := Framed.projection (A.binding t N O s)

variable {a b : J} (e : a ≅ b)

/-- 逆の名前による引き戻しと値対象の表示の同時変更。 -/
def standard : FiberLift (A.projection t N O s) e :=
  Framed.lift (A.binding t N O s) ((D t).fixedStandard G N e)

/-- 各実現の座標を選んだ後でも同じ射影への持ち上げを得る。 -/
def chosen (c : ∀ X : ((D t).fixedProjection G N).Fiber a,
    (D t).FixedCoordinates G b ((D t).canonical X.val.val (eqToIso X.property ≪≫ e)).obj.fiber) :
    FiberLift (A.projection t N O s) e :=
  Framed.lift (A.binding t N O s) ((D t).fixedChosen G N e c)

/-- 指定した完全対応とその逆の輸送は随伴同値を与える。 -/
def transport : (A.projection t N O s).Fiber a ≌ (A.projection t N O s).Fiber b :=
  (A.standard t N O s e).equivalence (A.standard t N O s e.symm)

/-- 同じ固定係数上の実現の輸送は、値対象の可換式を満たすすべての射に強い。 -/
theorem bijective (X : (A.projection t N O s).Fiber a)
    (Y : Framed _ _ _ _ (A.binding t N O s))
    (f : (A.projection t N O s).obj ((A.standard t N O s e).obj X).val ⟶
      (A.projection t N O s).obj Y) :
    Function.Bijective (Ariadne.precompLift (A.projection t N O s)
      ((A.standard t N O s e).iso X).hom (Z := Y) f) :=
  Framed.bijective _ _ X Y f

end SHIGURE.Transport.Exact.Row.Match
