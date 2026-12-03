import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeTransport

/-! # Carrier evaluation of referenced model transport -/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j jh m h q q' qh

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

open NativeTheoryPullbacks

variable {J : Type j} [Category.{jh} J]

/-- A native model interchange, projected to the four carrier functors. -/
theorem readMappedSquare
    {X₀ Y₀ X₁ Y₁ C₀ C₁ : Type*}
    [Category* X₀] [Category* Y₀] [Category* X₁] [Category* Y₁] [Category* C₀] [Category* C₁]
    (P₀ : Y₀ ⥤ X₀) (P₁ : Y₁ ⥤ X₁) (L : X₀ ⥤ X₁) (R : Y₀ ⥤ Y₁)
    (A₀ : X₀ ⥤ C₀) (B₀ : Y₀ ⥤ C₀) (A₁ : X₁ ⥤ C₁) (B₁ : Y₁ ⥤ C₁)
    (C : C₀ ⥤ C₁) (e : P₀ ⋙ L = R ⋙ P₁)
    (p₀ : P₀ ⋙ A₀ = B₀) (p₁ : P₁ ⋙ A₁ = B₁) (l : L ⋙ A₁ = A₀ ⋙ C) (r : R ⋙ B₁ = B₀ ⋙ C)
    {X : X₀} {Y : Y₀} (h : X ⟶ P₀.obj Y) :
    A₁.map (L.map h ≫ eqToHom (Functor.congr_obj e Y)) ≫ eqToHom (Functor.congr_obj p₁ (R.obj Y)) =
      eqToHom (Functor.congr_obj l X) ≫ C.map (A₀.map h ≫ eqToHom (Functor.congr_obj p₀ Y)) ≫
        eqToHom (Functor.congr_obj r Y).symm := by
  have read := (eqToHom l).naturality h
  simp only [Functor.comp_map, eqToHom_app] at read
  have tail :
      A₁.map (eqToHom (Functor.congr_obj e Y)) ≫ eqToHom (Functor.congr_obj p₁ (R.obj Y)) =
        eqToHom (Functor.congr_obj l (P₀.obj Y)) ≫ C.map (eqToHom (Functor.congr_obj p₀ Y)) ≫
          eqToHom (Functor.congr_obj r Y).symm := by
    simp only [eqToHom_map, eqToHom_trans]
  calc
    _ = A₁.map (L.map h) ≫
      (A₁.map (eqToHom (Functor.congr_obj e Y)) ≫ eqToHom (Functor.congr_obj p₁ (R.obj Y))) := by
      rw [Functor.map_comp, Category.assoc]
    _ = (A₁.map (L.map h) ≫ eqToHom (Functor.congr_obj l (P₀.obj Y))) ≫
          C.map (eqToHom (Functor.congr_obj p₀ Y)) ≫ eqToHom (Functor.congr_obj r Y).symm := by
      rw [tail, Category.assoc]
    _ = _ := by rw [read, Category.assoc, ← Category.assoc (C.map (A₀.map h)), ← Functor.map_comp]

/-- The evaluated transported symbols use the actual native square. -/
theorem evaluatedTransport {K : Type q} {K' : Type q'}
    [Category.{qh} K] [Category.{qh} K']
    {D₀ : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {D₁ : NativeTheoryPullbacks.{j,jh,m,h,q',qh} J K'}
    {M₀ : K} {M₁ : K'} (V : ModelTransport D₀ D₁) (v : V.fixed.obj M₀ ≅ M₁)
    (P : PrimitiveTheoryMode (D₀.semantics M₀)) (Q : PrimitiveTheoryMode (D₁.semantics M₁))
    {a b : J} (f : a ⟶ b) (A : D₀.Models M₀ a) (B : D₀.Models M₀ b) (H : P.Symbols f A B) :
    Q.evaluate f ((V.lift v a).obj A) ((V.lift v b).obj B) (P.transportSymbols Q (V.strong v) f A B H) =
      (V.lift v a).map (P.evaluate f A B H) ≫ eqToHom (Functor.congr_obj (V.square v f) B) := by
  have checked := P.evaluate_transport Q (V.strong v) f A B H
  rw [V.strong_app_square] at checked
  exact checked

/-- Transfer a carrier calculation on native model arrows to the same original symbols. -/
theorem transportReadComponent {K : Type q} {K' : Type q'}
    [Category.{qh} K] [Category.{qh} K']
    {D₀ : NativeTheoryPullbacks.{j,jh,m,h,q,qh} J K}
    {D₁ : NativeTheoryPullbacks.{j,jh,m,h,q',qh} J K'}
    {C₀ C₁ : Type*} [Category* C₀] [Category* C₁]
    {M₀ : K} {M₁ : K'} (V : ModelTransport D₀ D₁) (v : V.fixed.obj M₀ ≅ M₁)
    (P : PrimitiveTheoryMode (D₀.semantics M₀)) (Q : PrimitiveTheoryMode (D₁.semantics M₁))
    (L : D₀.CarrierAction C₀) (R : D₁.CarrierAction C₁)
    {a b : J} (f : a ⟶ b) (A : D₀.Models M₀ a) (B : D₀.Models M₀ b)
    (s : L.SortType a) (t : R.SortType a)
    (move : ((L.carriers a).obj A.endpoint s ⟶ (L.carriers b).obj B.endpoint (L.onSort f s)) →
      ((R.carriers a).obj ((V.lift v a).obj A).endpoint t ⟶
        (R.carriers b).obj ((V.lift v b).obj B).endpoint (R.onSort f t)))
    (reads : ∀ h : A ⟶ (D₀.refPull M₀ f).obj B,
      R.component f (B := (V.lift v b).obj B)
        ((V.lift v a).map h ≫ eqToHom (Functor.congr_obj (V.square v f) B)) t =
        move (L.component f (B := B) h s))
    (H : P.Symbols f A B) :
    R.component f (B := (V.lift v b).obj B)
      (Q.evaluate f ((V.lift v a).obj A) ((V.lift v b).obj B)
        (P.transportSymbols Q (V.strong v) f A B H)) t =
      move (L.component f (B := B) (P.evaluate f A B H) s) := by
  rw [evaluatedTransport V v P Q f A B H]
  exact reads _

end SHIGURE.SemanticChanges.OriginalPartII
