import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapEndpoints

/-! # Raw framed state maps on the actual overlap

The pullback comparisons act on arbitrary rectangular module maps. The
identities use no comparison of the bounded polynomial model records.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open PolynomialCandidatePairwiseFrames

/-- A module square identifies the same raw map in the transported frames. -/
private theorem normalize_of_module_square {C : Type*} [Category* C]
    {A B E F U V : C} (a : U ≅ A) (b : V ≅ B) (c : A ≅ E) (d : B ≅ F)
    (H : A ⟶ B) (K : E ⟶ F) (square : H ≫ d.hom = c.hom ≫ K) :
    a.hom ≫ H ≫ b.inv = (a ≪≫ c).hom ≫ K ≫ (b ≪≫ d).inv := by
  calc
    _ = a.hom ≫ (H ≫ d.hom) ≫ d.inv ≫ b.inv := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = a.hom ≫ (c.hom ≫ K) ≫ d.inv ≫ b.inv :=
      congrArg (fun z => a.hom ≫ z ≫ d.inv ≫ b.inv) square
    _ = _ := by simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]

section Raw
variable {X Y Z : Scheme.{u}} {sig tau : Signature.{u}}
  (m : sig.SortType → ℕ) (n : tau.SortType → ℕ)
  (E : sig.SortType → X.Modules) (F : tau.SortType → X.Modules)
  (a : ∀ s, RealizationFamilies.Marked.freeModuleSheaf X (m s) ≅ E s)
  (b : ∀ t, RealizationFamilies.Marked.freeModuleSheaf X (n t) ≅ F t)

/-- The normalized original rectangular state on a two-step pullback
agrees with its normalized state on the same actual composite pullback. -/
theorem framedPullbackComposite (f : Y ⟶ X) (g : Z ⟶ Y) {p : Z ⟶ X} (same : g ≫ f = p)
    (s : sig.SortType) (t : tau.SortType) (H : E s ⟶ F t) :
    (canonicalPulledFrame m (fun s => (Scheme.Modules.pullback f).obj (E s))
        (canonicalPulledFrame m E a f) g s).hom ≫
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map H) ≫
      (canonicalPulledFrame n (fun t => (Scheme.Modules.pullback f).obj (F t))
        (canonicalPulledFrame n F b f) g t).inv =
    (canonicalPulledFrame m E a p s).hom ≫ (Scheme.Modules.pullback p).map H ≫
      (canonicalPulledFrame n F b p t).inv := by
  cases same
  let left := canonicalPulledFrame m (fun s => (Scheme.Modules.pullback f).obj (E s))
    (canonicalPulledFrame m E a f) g s
  let right := canonicalPulledFrame n (fun t => (Scheme.Modules.pullback f).obj (F t))
    (canonicalPulledFrame n F b f) g t
  let comp := Scheme.Modules.pullbackComp g f
  have square : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map H) ≫
      (comp.app (F t)).hom = (comp.app (E s)).hom ≫ (Scheme.Modules.pullback (g ≫ f)).map H :=
    comp.hom.naturality H
  have leftComp : left ≪≫ comp.app (E s) = canonicalPulledFrame m E a (g ≫ f) s :=
    pulledFrame_comp m E a f g s
  have rightComp : right ≪≫ comp.app (F t) = canonicalPulledFrame n F b (g ≫ f) t :=
    pulledFrame_comp n F b f g t
  have norm := normalize_of_module_square left right (comp.app (E s)) (comp.app (F t))
    ((Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map H))
    ((Scheme.Modules.pullback (g ≫ f)).map H) square
  rw [leftComp, rightComp] at norm
  exact norm

/-- Reading the pulled original map in its two canonical frames agrees
with the pullback of its original normalized rectangular map. -/
theorem framedPullbackMap (f : Y ⟶ X) (s : sig.SortType) (t : tau.SortType)
    (H : E s ⟶ F t) :
    (canonicalPulledFrame m E a f s).hom ≫ (Scheme.Modules.pullback f).map H ≫
        (canonicalPulledFrame n F b f t).inv =
      (freeModuleSheafPullbackIso f (m s)).inv ≫
        (Scheme.Modules.pullback f).map ((a s).hom ≫ H ≫ (b t).inv) ≫
        (freeModuleSheafPullbackIso f (n t)).hom := by
  simp only [canonicalPulledFrame, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]

end Raw
end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
