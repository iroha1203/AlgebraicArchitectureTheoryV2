import Formal.SHIGURE.Part3.ConstrainedChanges.NativeNaturalStateTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.MonicTransportFamily

/-! # Original word observations over all coefficient algebras

Proposition 8.18 for an actual Part I model functor. Word naturality below is
proved from the actual model maps and from naturality of the arbitrary lift.
The all-algebra consumer uses the existing monic transport pseudofunctor;
no operation-preservation condition is imposed on the missing edge.
-/

universe u b bh

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeNaturalTransport

open CategoryTheory SHIGURE.SemanticChanges

variable {B : Type b} [Category.{bh} B] {S : Theory.{u}}
  (M : B ⥤ Model S) (D : S.signature.SortType → B ⥤ Type u)
  (m : ∀ s, D s ⟶ states M s)

/-- Naturality of a supplied lift is the actual carrier equation, at every coefficient map. -/
theorem lift_naturality {b c : B} (f : b ⟶ c) (s : S.signature.SortType)
    (x : (D s).obj b) :
    (M.map f).hom.onSort s ((m s).app b x) = (m s).app c ((D s).map f x) :=
  ConcreteCategory.congr_hom ((m s).naturality f).symm x

/-- Original Part I word domains remain defined after coefficient change. -/
theorem original_word_dom_map {b c : B} (f : b ⟶ c) {s t : S.signature.SortType}
    (w : OperationWord S.signature s t) (x : (D s).obj b)
    (hx : (m s).app b x ∈ w.domain (M.obj b).obj) :
    (m s).app c ((D s).map f x) ∈ w.domain (M.obj c).obj := by
  have result := w.domain_image_subset (M.map f).hom ⟨(m s).app b x, hx, rfl⟩
  simpa only [lift_naturality M D m f s x] using result

/-- Original term values commute with the same coefficient map after the arbitrary lift. -/
theorem original_word_value_map {b c : B} (f : b ⟶ c) {s t : S.signature.SortType}
    (w : OperationWord S.signature s t) (x : (D s).obj b)
    (hx : (m s).app b x ∈ w.domain (M.obj b).obj) :
    (M.map f).hom.onSort t ((w.eval (M.obj b).obj ((m s).app b x)).get hx) =
      (w.eval (M.obj c).obj ((m s).app c ((D s).map f x))).get
        (original_word_dom_map M D m f w x hx) := by
  have result := w.value_comm (M.map f).hom ((m s).app b x) hx
  simpa only [lift_naturality M D m f s x] using result

/-- Every natural observation of the original term commutes over every coefficient algebra. -/
theorem original_word_observation_map (O : B ⥤ Type u) {t : S.signature.SortType}
    (o : states M t ⟶ O) {b c : B} (f : b ⟶ c) {s : S.signature.SortType}
    (w : OperationWord S.signature s t) (x : (D s).obj b)
    (hx : (m s).app b x ∈ w.domain (M.obj b).obj) :
    O.map f (o.app b ((w.eval (M.obj b).obj ((m s).app b x)).get hx)) =
      o.app c ((w.eval (M.obj c).obj ((m s).app c ((D s).map f x))).get
        (original_word_dom_map M D m f w x hx)) := by
  exact (ConcreteCategory.congr_hom (o.naturality f).symm _).trans
    (congrArg (fun y => o.app c y) (original_word_value_map M D m f w x hx))

variable {k : Type u} [CommRing k] {S₀ T₀ : Theory.{u}}
  {M₁ : CommAlgCat.{u} k ⥤ Model S₀} {M₀ : CommAlgCat.{u} k ⥤ Model T₀}
  {j : Interpretation S₀ T₀}

/-- The actual natural model map and arbitrary natural lift are read over all R-algebras. -/
def overAlgebra (R : CommAlgCat.{u} k) (h : M₁ ⟶ M₀ ⋙ j.pullback)
    (D₀ : S₀.signature.SortType → CommAlgCat.{u} k ⥤ Type u)
    (inc : ∀ s, D₀ s ⟶ states (M₀ ⋙ j.pullback) s)
    (lift : ∀ s, D₀ s ⟶ states M₁ s)
    (hm : ∀ s, lift s ≫ semantic h s = inc s) (monic : ∀ s, Mono (inc s))
    (s : S₀.signature.SortType) : AlgebraTransportGroupoid R := by
  letI : Mono (inc s) := monic s
  exact algebraTransportToMain R (states (M₀ ⋙ j.pullback) s) (states M₁ s)
    (D₀ s) (semantic h s) (inc s)
    (Transport.precompose (⟨lift s, hm s⟩ : Transport (semantic h s) (inc s)) (Under.forget R))

/-- All-algebra restriction retains the specified arbitrary lift at every test algebra. -/
theorem overAlgebra_lift (R : CommAlgCat.{u} k) (h : M₁ ⟶ M₀ ⋙ j.pullback)
    (D₀ : S₀.signature.SortType → CommAlgCat.{u} k ⥤ Type u)
    (inc : ∀ s, D₀ s ⟶ states (M₀ ⋙ j.pullback) s)
    (lift : ∀ s, D₀ s ⟶ states M₁ s)
    (hm : ∀ s, lift s ≫ semantic h s = inc s) (monic : ∀ s, Mono (inc s))
    (s : S₀.signature.SortType) (A : Under R) :
    (overAlgebra R h D₀ inc lift hm monic s).of.obj.transport.map.app A =
      (lift s).app A.right := rfl

/-- The all-algebra consumer commutes with the actual monic-family coefficient action. -/
theorem overAlgebra_restriction {R R' : CommAlgCat.{u} k} (f : R ⟶ R')
    (h : M₁ ⟶ M₀ ⋙ j.pullback)
    (D₀ : S₀.signature.SortType → CommAlgCat.{u} k ⥤ Type u)
    (inc : ∀ s, D₀ s ⟶ states (M₀ ⋙ j.pullback) s)
    (lift : ∀ s, D₀ s ⟶ states M₁ s)
    (hm : ∀ s, lift s ≫ semantic h s = inc s) (monic : ∀ s, Mono (inc s))
    (s : S₀.signature.SortType) :
    (algebraTransportRestriction f).obj (overAlgebra R h D₀ inc lift hm monic s) =
      overAlgebra R' h D₀ inc lift hm monic s := rfl

/-- Declaration restriction and restriction to all R-algebras use exactly the same primitive values. -/
theorem overAlgebra_declaration_exchange (R : CommAlgCat.{u} k)
    {V : Type u} [Quiver.{u} V]
    (τ : @WordTranslation V S₀.signature.SortType _ (OperationWord.quiver S₀.signature)) :
    letI := OperationWord.quiver S₀.signature
    ((family M₁).precompose (Under.forget R)).restrict τ =
      ((family M₁).restrict τ).precompose (Under.forget R) := rfl

end SHIGURE.ConstrainedChanges.NativeNaturalTransport
