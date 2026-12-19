import Formal.SHIGURE.Part5.Geometry.RootBase

/-!
# 定理16.9・補題D.6　根スキームの基底変更と支持の包含

## Implementation notes

係数の表示を与える射と基底の射の可換性だけを使い、アフィン表示での引き戻しと
相対根スキームを定める引き戻しを合成する。これにより重なりのアフィン性を要しない。
変更後の多項式を `P.map b` に固定すると、読み出しを引き戻してから積を取った場合に
スキームの型を移送する必要がある。そこで多項式の等式を `AdjoinRoot.map` の整除に使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' : Type u} [CommRing A] [CommRing A'] {B B' : Scheme.{u}}
  {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')}
  {P Q : A[X]} {P' Q' : A'[X]} (b : A →+* A') (g : B' ⟶ B)
  (w : t' ≫ Spec.map (ofHom b) = g ≫ t) (m : P.map b = P')

/-- 補題D.6 のアフィン基底変更を、係数変更後の多項式の等式 `m` に沿って書き直す。 -/
private theorem model_isPullback :
    IsPullback (Spec.map (ofHom (AdjoinRoot.map b P P' m.symm.dvd)))
      (projection P') (projection P) (Spec.map (ofHom b)) := by
  subst P'
  exact isPullback_spec_map P b

/-- 定理16.9 の基底変更に伴う根スキームの射。係数の表示と基底変更の両立を `w`、
多項式の係数の引き戻しを `m` で表す。 -/
def transition : scheme t' P' ⟶ scheme t P :=
  (square t P).lift (toModel t' P' ≫ Spec.map (ofHom (AdjoinRoot.map b P P' m.symm.dvd)))
    (display t' P' ≫ g) (by
      rw [Category.assoc, (model_isPullback b m).w, ← Category.assoc, (square t' P').w,
        Category.assoc, w, Category.assoc])

/-- 定理16.9 の `transition` はアフィン表示で `m` が誘導する根代数の射に対応する。 -/
theorem transition_model :
    transition b g w m ≫ toModel t P =
      toModel t' P' ≫ Spec.map (ofHom (AdjoinRoot.map b P P' m.symm.dvd)) :=
  (square t P).lift_fst _ _ _

/-- 定理16.9 の `transition` は係数の表示と両立する任意の基底の射 `g` を覆う。 -/
theorem transition_display :
    transition b g w m ≫ display t P = display t' P' ≫ g :=
  (square t P).lift_snd _ _ _

/-- 定理16.9 で各項に補題D.1 を適用するための引き戻し正方形。
基底の射と係数の表示の可換性 `w` および係数変更による多項式の等式 `m` を使う。 -/
theorem transition_isPullback :
    IsPullback (transition b g w m) (display t' P') (display t P) g := by
  refine IsPullback.of_right ?_ (transition_display b g w m) (square t P)
  rw [transition_model, ← w]
  exact (square t' P').paste_horiz (model_isPullback b m)

/-- 定理16.9 で基底変更と面への制限を比較するための可換性。
構成16.8 の支持の包含が与える整除を `h` とし、変更後の整除 `h'` は
`Polynomial.map_dvd` と両多項式の係数変更の等式 `m`, `n` から得られる。 -/
theorem embed_transition (n : Q.map b = Q') (h : Q ∣ P) (h' : Q' ∣ P') :
    embed t' h' ≫ transition b g w m = transition b g w n ≫ embed t h := by
  apply (square t P).hom_ext
  · rw [Category.assoc, transition_model, ← Category.assoc, embed_model,
      Category.assoc, Category.assoc _ (embed t h), embed_model, ← Category.assoc
        (transition b g w n), transition_model, Category.assoc]
    subst P' Q'
    rw [← (isPullback_inclusion_map h b).w]
  · rw [Category.assoc, transition_display, ← Category.assoc, embed_display,
      Category.assoc, embed_display, transition_display]

end SHIGURE.Diagnostic.RootFamily
