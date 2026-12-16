import Formal.SHIGURE.Part4.DoubleDescent.PolySupportWritten

/-! # Declaration restriction of polynomial coefficient models in Setting 10.1

## Implementation notes

An arbitrary quasi-inverse to the field equivalence could replace each
retained bundle by an isomorphic one. Use `copyObj` to identify the restricted
fields with those of the explicit reduct, then lift the arrows through the
fully faithful comparison. This keeps the original bundles definitionally
and allows direct comparison of the linear maps in Theorem 10.3.
-/

noncomputable section
namespace SHIGURE.PolySupport
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
  DeclarationContext.Selected DeclFields PolyDecl PolyBridge

universe u
variable {S : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}

/-- The identity case of declaration restriction recovers the original
coefficient model, including both kinds of bounded polynomial operations. -/
theorem reduct_self (A : Whole r b S U) : reduct (le_refl U) A = A :=
  realize_decompose A

/-- Nested restrictions to supports in Definition 10.2 recover the same
coefficient model as restriction directly to the smaller support. -/
theorem reduct_comp (h : V ≤ U) (g : W ≤ V) (A : Whole r b S U) :
    reduct g (reduct h A) = reduct (g.trans h) A :=
  congrArg (fun B : LocalData r b S V => realize ((res (rules S P r b) g).obj B))
    (decompose_reduct h A)

variable (r b)

/-- Restrict all structure maps of the total polynomial fragment of
Setting 10.1 at the prescribed ranks and degree bounds. -/
def restriction (S : Scheme.{u}) (h : V ≤ U) : Whole r b S U ⥤ Whole r b S V :=
  letI := fields_isEquivalence r b S V
  let F := (fields r b S U ⋙ res (rules S P r b) h).copyObj
    (fun X => (fields r b S V).obj (reduct h X))
    (fun X => (eqToIso (decompose_reduct h X)).symm)
  Functor.Faithful.div F (fields r b S V) (reduct h) (fun _ => rfl)
    (fun {X Y} f => (fields r b S V).preimage (X := reduct h X) (Y := reduct h Y) (F.map f))
    (by
      intro X Y f
      exact heq_of_eq ((fields r b S V).map_preimage
        (X := reduct h X) (Y := reduct h Y) (F.map f)))

/-- The restriction functor gives the declaration fields and arrows used
in the descent comparison of Theorem 10.3. -/
theorem restriction_fields (S : Scheme.{u}) (h : V ≤ U) :
    restriction r b S h ⋙ fields r b S V = fields r b S U ⋙ res (rules S P r b) h := by
  letI := fields_isEquivalence r b S V
  refine CategoryTheory.Functor.ext (fun X => decompose_reduct h X) ?_
  intro X Y f
  exact (fields r b S V).map_preimage (X := reduct h X) (Y := reduct h Y) _

/-- At each retained sort the restriction functor keeps the underlying
linear map, including for noninvertible arrows in Definition 10.2. -/
theorem restriction_map (h : V ≤ U) {X Y : Whole r b S U} (f : X ⟶ Y) (s : SortName V) :
    ((restriction r b S h).map f).onSort s = f.onSort (SheafBridge.includeSort h s) := by
  let π : LocalData r b S V ⥤ S.Modules :=
    atSort (R := rules S P r b) s.val s.property ⋙
      ObjectProperty.ι (show ObjectProperty S.Modules from IsFiniteLocallyFreeModule)
  have e := congrArg (fun F : Whole r b S U ⥤ LocalData r b S V => F ⋙ π)
    (restriction_fields r b S h)
  exact eq_of_heq (Functor.hcongr_hom e f)

end SHIGURE.PolySupport
