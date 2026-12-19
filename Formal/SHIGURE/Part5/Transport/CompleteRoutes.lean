import Formal.SHIGURE.Part5.Transport.ContextSquare

/-!
# 系14.10a　目標の文脈変更を元の作用から作る

## Implementation notes

二つの文脈でそれぞれ記録の逆対応を用いる。端点と固定対象では
意味圏の交換同型を逆の向きで使い、一つの同定を挟んだときに打ち消す。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v i k w u' v' i' k' w' s t a b s' t' a' b' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Reindex
variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}
    {C : Type s} [Groupoid.{t} C] {M : Type a} [Category.{b} M]
    {D : Type s'} [Groupoid.{t'} D] {N : Type a'} [Category.{b'} N]
    {T : X.C ⥤ C} {U : C ⥤ X.C} (h : T ⋙ U ≅ 𝟭 X.C) (F : X.M ⥤ M)
    {S : Y.C ⥤ D} {V : D ⥤ Y.C} (k : S ⋙ V ≅ 𝟭 Y.C) (G : Y.M ⥤ N)
    {A : Type m} {B : Type n} (j : X.E ≃ A) (l : Y.E ≃ B)
    (r : Formula (EndpointFiber (U ⋙ X.P ⋙ F) (F.obj X.a)) A) (R : Set A)
    (q : Formula (EndpointFiber (V ⋙ Y.P ⋙ G) (G.obj Y.a)) B) (Q : Set B)
    (f : Route X Y) {L : M ⥤ N} (σ : f.B ⋙ G ≅ F ⋙ L)

/-- 目標の許容記録と評価条件。 -/
def stage (X : Stage.{u,v,i,k,w}) (U : C ⥤ X.C) (F : X.M ⥤ M)
    (r : Formula (EndpointFiber (U ⋙ X.P ⋙ F) (F.obj X.a)) A) (R : Set A) : Stage :=
  ⟨C,M,U ⋙ X.P ⋙ F,F.obj X.a,A,r,R⟩

/-- 完全対応による横の経路。 -/
def across : Route X (stage X U F r R) :=
  ⟨T,F,Functor.isoWhiskerRight h (X.P ⋙ F),Iso.refl _,j⟩

/-- 目標の縦の経路。記録を戻し、元の制限または係数変更を適用した後で再度運ぶ。 -/
def down (U : C ⥤ X.C) (j : X.E ≃ A)
    (r : Formula (EndpointFiber (U ⋙ X.P ⋙ F) (F.obj X.a)) A) (R : Set A) :
    Route (stage X U F r R) (stage Y V G q Q) where
  L := U ⋙ f.L ⋙ S
  B := L
  e := Functor.isoWhiskerLeft (U ⋙ f.L) (Functor.isoWhiskerRight k (Y.P ⋙ G)) ≪≫
    Functor.isoWhiskerLeft U (Functor.isoWhiskerRight f.e G) ≪≫
    Functor.isoWhiskerLeft (U ⋙ X.P) σ
  δ := σ.symm.app X.a ≪≫ G.mapIso f.δ
  j x := l (f.j (j.symm x))

/-- 記録は始点の往復、意味圏は標準比較で結ぶ。 -/
def compare : Route.Comparison
    (f.thenDo (across k G l q Q))
    ((across h F j r R).thenDo (down F k G l q Q f σ U j r R)) :=
  ⟨Functor.isoWhiskerRight h.symm (f.L ⋙ S),σ⟩

end SHIGURE.Transport.Solution.Complete.Reindex
