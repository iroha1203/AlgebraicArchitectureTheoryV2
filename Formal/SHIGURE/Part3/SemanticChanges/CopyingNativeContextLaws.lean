import Formal.SHIGURE.Part3.SemanticChanges.CopyingNativeContextTransport
import Formal.SHIGURE.Part2.Recovery.SelectedNative
import Formal.SHIGURE.Part1.ContextSelectedRoundtrip

/-! Strict identity and composition of named restriction on copying models. -/

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace SHIGURE.Copying

open DeclarationContext.Selected

variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P}
variable {S : Scheme.{u}}

private theorem eq_of_same_sections {T : Signature.{u}}
    {A B : SheafStructure T (Scheme.zariskiTopology.over S)}
    (hc : A.carrier = B.carrier) (h : ∀ X, A.sections X = B.sections X) : A = B := by
  rcases A with ⟨X, af, ar, ad, ap, aq⟩
  rcases B with ⟨Y, bf, br, bd, bp, bq⟩
  change X = Y at hc
  subst Y
  let A : SheafStructure T (Scheme.zariskiTopology.over S) := ⟨X, af, ar, ad, ap, aq⟩
  let B : SheafStructure T (Scheme.zariskiTopology.over S) := ⟨X, bf, br, bd, bp, bq⟩
  change ∀ Y, A.sections Y = B.sections Y at h
  have getRelation {a b : Structure T} (e : a = b) (r : T.Rel) :
      HEq (a.relation r) (b.relation r) := by cases e; rfl
  have getDomain {a b : Structure T} (e : a = b) (p : T.Partial) :
      HEq (a.partialDomain p) (b.partialDomain p) := by cases e; rfl
  have getTotal {a b : Structure T} (e : a = b) (f : T.Total) :
      HEq (a.total f) (b.total f) := by cases e; rfl
  have getQuantity {a b : Structure T} (e : a = b) (q : T.Quantity) :
      HEq (a.quantity q) (b.quantity q) := by cases e; rfl
  have getPartial {a b : Structure T} (e : a = b) (p : T.Partial) :
      HEq (a.partialValue p) (b.partialValue p) := by cases e; rfl
  have predExt {F : ZariskiSheaf S} {Q R : SheafPredicate F}
      (e : Q.carrier = R.carrier) : Q = R := by cases Q; cases R; cases e; rfl
  have er : ar = br := by
    funext r
    apply predExt
    ext Y a
    have e := eq_of_heq (getRelation (h Y) r)
    change a ∈ (ar r).carrier.obj Y ↔ a ∈ (br r).carrier.obj Y
    change (ar r).carrier.obj Y = (br r).carrier.obj Y at e
    rw [e]
  have ed : ad = bd := by
    funext p
    apply predExt
    ext Y a
    have e := eq_of_heq (getDomain (h Y) p)
    change a ∈ (ad p).carrier.obj Y ↔ a ∈ (bd p).carrier.obj Y
    change (ad p).carrier.obj Y = (bd p).carrier.obj Y at e
    rw [e]
  have ef : af = bf := by
    funext f
    ext Y a
    exact congrFun (eq_of_heq (getTotal (h Y) f)) a
  have eq : aq = bq := by
    funext q
    ext Y a
    exact congrFun (eq_of_heq (getQuantity (h Y) q)) a
  cases ed
  have ep : ap = bp := by
    funext p
    ext Y a
    exact congrFun (eq_of_heq (getPartial (h Y) p)) a
  cases er
  cases ef
  cases eq
  cases ep
  rfl

/-- Identity restriction preserves every named declaration and its sections. -/
theorem restrictCopyingPresentation_id (U : DeclarationContext P) (S : Scheme.{u}) :
    restrictCopyingPresentation (le_refl U) S = 𝟭 _ := by
  have obj (A : (zariskiCopyingProperty (theory U) S).FullSubcategory) :
      (restrictCopyingPresentation (le_refl U) S).obj A = A := by
    apply ObjectProperty.FullSubcategory.ext
    refine eq_of_same_sections (A := ((restrictCopyingPresentation (le_refl U) S).obj A).obj)
      (B := A.obj) rfl ?_
    intro Y
    change (restrictDeclarations (namesOfLE (le_refl U)) A.obj).sections Y = A.obj.sections Y
    rw [restrictDeclarations_sections]
    apply (Function.LeftInverse.injective read_write_structure)
    rw [← writeStructure_namesOfLE_restrict, ContextStructure.restrict_id]
  refine CategoryTheory.Functor.ext obj ?_
  intro A B f
  apply ObjectProperty.hom_ext _
  apply SheafStructure.Hom.ext
  funext s
  have maps {X Y : (zariskiCopyingProperty (theory U) S).FullSubcategory} (e : X = Y) :
      (eqToHom e).hom.onSort s = eqToHom (congrArg (fun A => A.obj.carrier s) e) := by cases e; rfl
  change f.hom.onSort s = (eqToHom (obj A)).hom.onSort s ≫
    f.hom.onSort s ≫ (eqToHom (obj B).symm).hom.onSort s
  simp only [maps, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Composition forgets exactly the declarations omitted by the smaller context. -/
theorem restrictCopyingPresentation_comp (inside : V ≤ U) (smaller : W ≤ V) (S : Scheme.{u}) :
    restrictCopyingPresentation inside S ⋙ restrictCopyingPresentation smaller S =
      restrictCopyingPresentation (smaller.trans inside) S := by
  have obj (A : (zariskiCopyingProperty (theory U) S).FullSubcategory) :
      ((restrictCopyingPresentation inside S ⋙ restrictCopyingPresentation smaller S).obj A) =
      (restrictCopyingPresentation (smaller.trans inside) S).obj A := by
    apply ObjectProperty.FullSubcategory.ext
    refine eq_of_same_sections
      (A := ((restrictCopyingPresentation inside S ⋙ restrictCopyingPresentation smaller S).obj A).obj)
      (B := ((restrictCopyingPresentation (smaller.trans inside) S).obj A).obj) rfl ?_
    intro Y
    change (restrictDeclarations (namesOfLE smaller) (restrictDeclarations (namesOfLE inside) A.obj)).sections Y =
      (restrictDeclarations (namesOfLE (smaller.trans inside)) A.obj).sections Y
    rw [restrictDeclarations_sections, restrictDeclarations_sections, restrictDeclarations_sections]
    apply (Function.LeftInverse.injective read_write_structure)
    rw [← writeStructure_namesOfLE_restrict, ← writeStructure_namesOfLE_restrict,
      ← writeStructure_namesOfLE_restrict, ContextStructure.restrict_comp]
  refine CategoryTheory.Functor.ext obj ?_
  intro A B f
  apply ObjectProperty.hom_ext _
  apply SheafStructure.Hom.ext
  funext s
  have maps {X Y : (zariskiCopyingProperty (theory W) S).FullSubcategory} (e : X = Y) :
      (eqToHom e).hom.onSort s = eqToHom (congrArg (fun A => A.obj.carrier s) e) := by cases e; rfl
  let t := (namesOfLE (smaller.trans inside)).onSort s
  change f.hom.onSort t = (eqToHom (obj A)).hom.onSort s ≫
    f.hom.onSort t ≫ (eqToHom (obj B).symm).hom.onSort s
  simp only [maps, eqToHom_refl, Category.id_comp]
  change f.hom.onSort t = f.hom.onSort t ≫ 𝟙 (B.obj.carrier t)
  exact (Category.comp_id (f.hom.onSort t)).symm

end SHIGURE.Copying
