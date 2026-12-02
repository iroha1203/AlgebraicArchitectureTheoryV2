import Formal.SHIGURE.Part2.Realizations.CopyingMode
import Formal.SHIGURE.Part2.Recovery.DeclarationRestriction
import Formal.SHIGURE.Part3.SemanticChanges.SourceInputFrames

/-!
# Ordered input profiles in the copying mode

Setting 7.1 reads a source input in the target model of the same realization
mode. In the copying mode, its comparison is the Part II map of assignment
sheaves, as verified on the sections of every test scheme.
-/

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace SHIGURE.SemanticChanges.CopyingPrograms

open Copying

variable {S : Scheme.{u}} {source target : Signature.{u}}

/-- The full-to-interpreted comparison in the copying rule fixes every section of the tuple. -/
private theorem inputComparison_app (sig : Signature.{u}) (A : sig.SortType → ZariskiSheaf S)
    (Γ : List sig.SortType) (U : (Over S)ᵒᵖ) (a : (sheafTuple A Γ).val.obj U) :
    (((copyingStructureRule sig S).inputComparison Γ).app A).val.app U a = a := by
  cases Γ with
  | nil => exact (Assignment.eq_empty _).trans (Assignment.eq_empty a).symm
  | cons s Γ =>
    cases Γ with
    | nil =>
      apply Assignment.ext
      intro t i
      cases i with
      | here => rfl
      | there i => exact nomatch i
    | cons t Γ => rfl

/-- The cons splitting in `orderedFullInput` packs a head section and an already packed tail. -/
private theorem fullInput_cons_app (sig : Signature.{u}) (A : sig.SortType → ZariskiSheaf S)
    (s : sig.SortType) (Γ : List sig.SortType) (U : (Over S)ᵒᵖ)
    (x : (A s).val.obj U) (w : (orderedCarrierWord (copyingStructureRule sig S) (Γ.map A)).val.obj U) :
    (orderedFullInput (copyingStructureRule sig S) A (s :: Γ)).inv.val.app U (x, w) =
      Assignment.cons (X := fun t => (A t).val.obj U) (s := s) (Γ := Γ) x
        ((orderedFullInput (copyingStructureRule sig S) A Γ).inv.val.app U w) := by
  rfl

/-- Transporting a copying word along a tail equality retains its head section. -/
private theorem cast_word_cons (sig : Signature.{u}) (X : ZariskiSheaf S)
    {xs ys : List (ZariskiSheaf S)} (e : xs = ys) (U : (Over S)ᵒᵖ) (x : X.val.obj U)
    (w : (orderedCarrierWord (copyingStructureRule sig S) xs).val.obj U) :
    (eqToHom (congrArg (orderedCarrierWord (copyingStructureRule sig S)) (congrArg (List.cons X) e))).val.app U
        (x, w) =
      (x, (eqToHom (congrArg (orderedCarrierWord (copyingStructureRule sig S)) e)).val.app U w) := by
  cases e
  rfl

/-- Sectionwise packing commutes with assigning each variable its translated sort. -/
private theorem rename_fullInput_app (σ : source.SortType → target.SortType)
    (A : target.SortType → ZariskiSheaf S) (Γ : List source.SortType) (U : (Over S)ᵒᵖ)
    (w : (orderedCarrierWord (copyingStructureRule target S) ((Γ.map σ).map A)).val.obj U) :
    Assignment.mapSorts (X := fun t => (A t).val.obj U) σ
        ((orderedFullInput (copyingStructureRule source S) (A ∘ σ) Γ).inv.val.app U
          ((eqToHom (congrArg (orderedCarrierWord (copyingStructureRule target S))
            (List.map_map (f := σ) (g := A) (l := Γ)))).val.app U w)) =
      (orderedFullInput (copyingStructureRule target S) A (Γ.map σ)).inv.val.app U w := by
  induction Γ with
  | nil => exact (Assignment.eq_empty _).trans (Assignment.eq_empty _).symm
  | cons s Γ ih =>
    obtain ⟨x, w⟩ := w
    let e := List.map_map (f := σ) (g := A) (l := Γ)
    change Assignment.mapSorts (X := fun t => (A t).val.obj U) σ
        ((orderedFullInput (copyingStructureRule source S) (A ∘ σ) (s :: Γ)).inv.val.app U
          ((eqToHom (congrArg (orderedCarrierWord (copyingStructureRule target S))
            (congrArg (List.cons (A (σ s))) e))).val.app U (x, w))) =
      (orderedFullInput (copyingStructureRule target S) A (σ s :: Γ.map σ)).inv.val.app U (x, w)
    rw [cast_word_cons target (A (σ s)) e U x w,
      fullInput_cons_app source (A ∘ σ) s Γ, fullInput_cons_app target A (σ s) (Γ.map σ),
      Assignment.mapSorts_cons, ih w]

/-- The actual Part II assignment map realizes the source profile required in Setting 7.1
for every sort map and every ordered context in the copying mode. -/
theorem sourceWord_renameTuple (σ : source.SortType → target.SortType)
    (A : SheafStructure target (Scheme.zariskiTopology.over S)) (Γ : List source.SortType) :
    CanonicalPrimitive.sourceWord (r₀ := copyingStructureRule source S) (r₁ := copyingStructureRule target S)
        rfl σ A Γ ≫ renameTuple σ A.carrier Γ =
      orderedInputPresentation (copyingStructureRule target S) (Γ.map σ) A.carrier := by
  apply Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext (C := Type u)
  intro w
  change Assignment.mapSorts (X := fun t => (A.carrier t).val.obj U) σ
      ((((copyingStructureRule source S).inputComparison Γ).app (A.carrier ∘ σ)).val.app U
        ((orderedFullInput (copyingStructureRule source S) (A.carrier ∘ σ) Γ).inv.val.app U
          ((eqToHom (congrArg (orderedCarrierWord (copyingStructureRule target S))
            (List.map_map (f := σ) (g := A.carrier) (l := Γ)))).val.app U w))) =
    (((copyingStructureRule target S).inputComparison (Γ.map σ)).app A.carrier).val.app U
      ((orderedFullInput (copyingStructureRule target S) A.carrier (Γ.map σ)).inv.val.app U w)
  rw [inputComparison_app source (A.carrier ∘ σ) Γ, inputComparison_app target A.carrier (Γ.map σ)]
  exact rename_fullInput_app σ A.carrier Γ U w

end SHIGURE.SemanticChanges.CopyingPrograms
