import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramObjectReplacement
import Mathlib.CategoryTheory.Equivalence

/-! # Strictification of fixed-diagram completions

Object injectivity is sufficient: the ambient shape may contain additional
arrows between fixed objects. All those arrows are transported by `copyObj`.

## Implementation notes

Object replacement uses mathlib `Functor.copyObj`, transporting every
ambient arrow by conjugation. Defining only the fixed object assignment
would omit the extra ambient arrows present for a nonfull inclusion.
-/

universe u v u₁ v₁ u₂ v₂
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
variable {J : Type u} [Category.{v} J] {K : Type u₁} [Category.{v₁} K]
  {A : Type u₂} [Category.{v₂} A]

/-- Replacement takes every fixed object to its literal prescribed value. -/
theorem completionReplacedObject_fixed (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) (D : DiagramCompletion ι fixed) (k : K) :
    completionReplacedObject ι fixed D (ι.obj k) = fixed.obj k := by
  classical
  unfold completionReplacedObject
  split_ifs with h
  · exact congrArg fixed.obj (hinj h.choose_spec)
  · exact (h ⟨k, rfl⟩).elim

/-- Transport lemma for Theorem 8.12, step 4. Equality of fixed objects reconciles two choices of
preimage when replacing an ambient vertex. -/
private theorem fixedIdentification_transport (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) (k' k : K) (hk : k' = k)
    (hj : ι.obj k' = ι.obj k) :
    (fixedIdentification ι fixed D).inv.app k' ≫
      eqToHom (congrArg D.fst.of.obj hj) ≫
      (fixedIdentification ι fixed D).hom.app k =
        eqToHom (congrArg fixed.obj hk) := by
  cases hk
  simp

/-- Cast lemma for Theorem 8.12, step 4. Rewriting the inverse via the target equality exposes the
factors needed to conjugate diagram arrows. -/
private theorem castIso_inv {X Y Z : A} (h : Y = Z) (e : X ≅ Y)
    (p : (X ≅ Y) = (X ≅ Z)) :
    (cast p e).inv = eqToHom h.symm ≫ e.inv := by
  cases h
  have hp : p = rfl := Subsingleton.elim _ _
  subst hp
  simp

/-- The transported fixed identification has precisely equality components. -/
theorem completionReplacedIdentification_app (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) (D : DiagramCompletion ι fixed) (k : K) :
    (completionReplacedIdentification ι fixed D).hom.app k =
      eqToHom (completionReplacedObject_fixed ι fixed hinj D k) := by
  classical
  change (completionObjectIso ι fixed D (ι.obj k)).inv ≫
    (fixedIdentification ι fixed D).hom.app k = _
  unfold completionObjectIso
  split_ifs with h
  · have hk : h.choose = k := hinj h.choose_spec
    have hobj : completionReplacedObject ι fixed D (ι.obj k) = fixed.obj h.choose := by
      simp only [completionReplacedObject, dif_pos h]
    simp only [id_eq, eq_mpr_eq_cast]
    rw [castIso_inv hobj.symm]
    simp only [Iso.trans_inv, eqToIso.inv, Category.assoc]
    calc
      _ = eqToHom hobj ≫ ((fixedIdentification ι fixed D).inv.app h.choose ≫
          eqToHom (congrArg D.fst.of.obj h.choose_spec) ≫
          (fixedIdentification ι fixed D).hom.app k) := by rfl
      _ = eqToHom hobj ≫ eqToHom (congrArg fixed.obj hk) :=
        congrArg (fun t => eqToHom hobj ≫ t)
          (fixedIdentification_transport ι fixed D h.choose k hk h.choose_spec)
      _ = _ := by simp only [eqToHom_trans]
  · exact (h ⟨k, rfl⟩).elim

/-- The whole restricted replacement diagram equals the prescribed diagram,
including all arrows of the fixed shape. -/
theorem completionReplacedDiagram_fixed (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) (D : DiagramCompletion ι fixed) :
    ι ⋙ completionReplacedDiagram ι fixed D = fixed :=
  Functor.ext_of_iso (completionReplacedIdentification ι fixed D)
    (completionReplacedObject_fixed ι fixed hinj D)
    (completionReplacedIdentification_app ι fixed hinj D)

/-- The specified identification itself is the equality identification;
its automorphism data is not discarded. -/
theorem completionReplacedIdentification_eqToIso (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) (D : DiagramCompletion ι fixed) :
    completionReplacedIdentification ι fixed D =
      eqToIso (completionReplacedDiagram_fixed ι fixed hinj D) := by
  apply Iso.ext
  apply NatTrans.ext
  funext k
  simpa only [eqToIso.hom, eqToHom_app] using
    completionReplacedIdentification_app ι fixed hinj D k

/-- Every completion has a strict replacement in the same genuine fiber. -/
def diagramStrictification (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) (D : DiagramCompletion ι fixed) :
    StrictDiagramCompletion ι fixed :=
  ⟨diagramCompletionObj ι fixed (completionReplacedDiagram ι fixed D)
    (completionReplacedIdentification ι fixed D),
    completionReplacedDiagram_fixed ι fixed hinj D,
    completionReplacedIdentification_eqToIso ι fixed hinj D⟩

/-- Equation (8.2) holds for the actual whole-diagram replacement comparison. -/
theorem completionReplacement_fixed_comparison (ι : K ⥤ J) (fixed : K ⥤ A)
    (D : DiagramCompletion ι fixed) :
    isoWhiskerLeft ι (completionReplacementIso ι fixed D) ≪≫
      completionReplacedIdentification ι fixed D = fixedIdentification ι fixed D := by
  simp [completionReplacedIdentification]

/-- Strictification is isomorphic to the original completion by a comparison
that preserves its complete specified fixed identification. -/
def diagramStrictificationIso (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) (D : DiagramCompletion ι fixed) :
    D ≅ (diagramStrictification ι fixed hinj D).obj :=
  CategoricalPullback.mkIso
    (Core.isoMk (completionReplacementIso ι fixed D))
    (eqToIso (Subsingleton.elim _ _)) (by
      apply Core.hom_ext
      apply NatTrans.ext
      funext k
      simp [diagramRestriction, diagramStrictification, diagramCompletionObj,
        endpointFiberObj, completionReplacedIdentification, fixedIdentification])

/-- Literal fixed completions meet every isomorphism class of completions. -/
theorem strictDiagramCompletion_essSurj (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) :
    (IsStrictDiagramCompletion ι fixed).ι.EssSurj where
  mem_essImage D := ⟨diagramStrictification ι fixed hinj D,
    ⟨(diagramStrictificationIso ι fixed hinj D).symm⟩⟩

/-- Theorem 8.12: strictification for object-injective fixed-shape inclusions.
The equivalence functor is the original full-subcategory inclusion. -/
def strictDiagramCompletionEquivalence (ι : K ⥤ J) (fixed : K ⥤ A)
    (hinj : Function.Injective ι.obj) :
    StrictDiagramCompletion ι fixed ≌ DiagramCompletion ι fixed := by
  letI := strictDiagramCompletion_essSurj ι fixed hinj
  letI : (IsStrictDiagramCompletion ι fixed).ι.IsEquivalence := {}
  exact (IsStrictDiagramCompletion ι fixed).ι.asEquivalence

end SHIGURE.ConstrainedChanges
