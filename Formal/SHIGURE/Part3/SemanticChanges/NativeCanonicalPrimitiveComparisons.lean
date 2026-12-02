import Formal.SHIGURE.Part3.SemanticChanges.NativePrimitiveReducts
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.NativePrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.NativeGuardedProgramTerms
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveReductExamples

/-!
# The shared comparison for a native interpretation

In Construction 7.5, the two restrictions of a target model to the common
signature agree because the chosen translation preserves the shared graphs,
relations and domains in both directions. This gives a natural comparison of
the actual named reduct functors, including on arbitrary structure maps.

## Implementation notes

The comparison between the two functors uses equality of the two restricted
structures. The independent endpoint identifications with a common reference
remain arbitrary isomorphisms. A full unary relation on two elements exhibits
the resulting nonidentity fixed component for a nonliteral translation.
-/

open CategoryTheory

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.NativeCartesian

variable {P Q : PrimitivePresentation.{u}} {sh : SharedSignature P.signature Q.signature}
variable {i : Interpretation P.theory Q.theory}

/-- Transporting a native model to an equal model transports each actual
carrier by the corresponding sortwise equality. -/
private theorem component_transport (K : Theory.{u}) {A B : (rule K).Category}
    (e : A = B) (s : K.signature.SortType) :
    (eqToHom e).val s = eqToHom (congrArg (fun N => (rule K).carrier N s) e) := by
  cases e
  rfl

/-- The carrier component of a native map commutes with changing its sort
along the name equality of the fixed witness. -/
private theorem component_naturality (K : Theory.{u}) {A B : (rule K).Category}
    (f : A ⟶ B) {s t : K.signature.SortType} (e : s = t) :
    f.val s ≫ eqToHom (congrArg ((rule K).carrier B) e) =
      eqToHom (congrArg ((rule K).carrier A) e) ≫ f.val t := by
  cases e
  simp

/-- Theorem 7.6 in native models uses the entire common primitive structure.
The witness supplies two derivations for every fixed operation graph,
relation and domain. Equality of reducts and naturality on every model map
are derived here. -/
def sharedPullback (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) :
    CanonicalPrimitive.SharedPullback
      (signatureRealization P.theory sh.left) (signatureRealization Q.theory sh.right)
      (P := pullback i) (σ := i.onSort) (carrierEq i) := by
  let K := signatureTheory sh.signature
  let L := (signatureRealization P.theory sh.left).reduct
  let R := (signatureRealization Q.theory sh.right).reduct
  let same (B : (rule Q.theory).Category) : L.obj ((pullback i).obj B) = R.obj B :=
    ObjectProperty.FullSubcategory.ext (w.pullback_reduct B)
  let compare : pullback i ⋙ L ≅ R := NatIso.ofComponents (fun B => eqToIso (same B)) (by
    intro A B f
    apply Subtype.ext
    funext s
    change f.val (i.onSort (sh.left.onSort s)) ≫ (eqToHom (same B)).val s =
      (eqToHom (same A)).val s ≫ f.val (sh.right.onSort s)
    rw [component_transport K, component_transport K]
    exact component_naturality Q.theory f (w.sorts s))
  refine ⟨closed, w.sorts, compare, ?_⟩
  intro B s
  change (eqToHom (same B)).val s ≫ eqToHom _ = eqToHom _
  rw [component_transport K, eqToHom_trans]

namespace SharedRelationExamples

open FixedRelationRepresentativeExample AmbientPredicateExamples

/-- Every structure on this unary signature is a model of its presentation. -/
private def modelOf (A : Structure signature) : (rule presentation.theory).Category :=
  ⟨A, fun l => nomatch l.val⟩

/-- The fixed signature retains the complete unary relation on each endpoint. -/
private abbrev reduct := (signatureRealization presentation.theory relationShared.left).reduct

/-- The forward map from empty to full fails the common-reference requirement
on the actual named native reducts, for every possible reference model. -/
theorem no_common_reference (M : (rule (signatureTheory signature)).Category)
    (e : reduct.obj (modelOf emptyRelation) ≅ M)
    (f : reduct.obj (modelOf ReferencedPrimitiveExamples.fullUnary) ≅ M) : False := by
  let g := (toModelHom (f ≪≫ e.symm).hom).hom
  let x : Assignment (show Model (signatureTheory signature) from
    reduct.obj (modelOf ReferencedPrimitiveExamples.fullUnary)).obj.carrier [()] := .cons () .empty
  exact g.relation_mem () x (Set.mem_univ _)

/-- The full relation allows the coordinate change exchanging the two
points of this native model. -/
private def boolStructure : Structure signature where
  carrier _ := Bool
  total n := nomatch n
  relation _ := Set.univ
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity n := nomatch n

/-- The nonidentity coordinate map preserves the actual unary relation. -/
private def flipMap : modelOf boolStructure ⟶ modelOf boolStructure :=
  ofModelHom (T := presentation.theory) (ObjectProperty.homMk {
    onSort := fun _ => Bool.not
    total_comm := fun n => nomatch n
    relation_mem := fun _ _ _ => Set.mem_univ _
    partial_mem := fun p => nomatch p
    partial_comm := fun p => nomatch p
    quantity_comm := fun n => nomatch n })

/-- The coordinate change is its own inverse as a structure-preserving map. -/
private def flipIso : modelOf boolStructure ≅ modelOf boolStructure where
  hom := flipMap
  inv := flipMap
  hom_inv_id := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type) _ _
    (fun x => by cases x <;> rfl))
  inv_hom_id := Subtype.ext (funext fun _ => ConcreteCategory.hom_ext (C := Type) _ _
    (fun x => by cases x <;> rfl))

/-- The interpretation sends the shared unary predicate to its duplicated
conjunction. Two actual endpoint references force its fixed comparison to
exchange false and true. -/
theorem nonidentity_fixed_value :
    let D := sharedPullback relation_closed (permitted (𝟙 (Discrete.mk ())))
    let A := modelOf boolStructure
    let M := reduct.obj A
    let l := signatureEndpoint presentation.theory relationShared.left A M (reduct.mapIso flipIso)
    let r := signatureEndpoint presentation.theory relationShared.right A M (Iso.refl M)
    D.fixedValue l r () false = true := rfl

end SharedRelationExamples

/-- Each written replacement in the actual interpretation has its own native
meaning on the independent target model. The guarded value is certified on
the same positive formula that represents the specified partial domain. -/
def programRealization {S T : Theory.{u}} (i : Interpretation S T) (B : Model T) :
    CanonicalPrimitive.ProgramRealization i (programInputPoints T) B where
  total f := ⟨(evaluation T).term B ((programs i).total f),
    represents_evaluation B ((programs i).total f)⟩
  relation r := ⟨predicateMono {x | (i.translation.relation r).Holds B.obj x},
    programPredicateDenotes B (i.translation.relation r)⟩
  domain p := ⟨predicateMono {x | (i.translation.partialDomain p).Holds B.obj x},
    programPredicateDenotes B (i.translation.partialDomain p)⟩
  partialValue p := ⟨(evaluation T).guarded B ((programs i).partialValue p),
    genuineGuarded_evaluation B ((programs i).partialValue p)⟩
  quantity q := ⟨(evaluation T).term B ((programs i).quantity q),
    represents_evaluation B ((programs i).quantity q)⟩

/-- The native case of Setting 7.1 for an arbitrary permitted representative.
Restricting terms and formulas to the chosen primitive profiles yields the
same diagram as the native model pullback, by Theorem 2.4. Both the pullback
on arrows and the comparison of the two named reducts are computed. -/
def interpretationData (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i) :
    CanonicalPrimitive.InterpretationData
      (signatureRealization P.theory sh.left) (signatureRealization Q.theory sh.right)
      (pullback i) i (programInputPoints Q.theory) where
  carrier := carrierEq i
  pull_map := fun _ _ => rfl
  reference := sharedPullback closed w
  inputs := (inputs P.theory Q.theory i.onSort).toSupported
  programs := programRealization i
  agreement B := NativeCartesian.agreement i B

/-- Theorem 7.6 for the native referenced categories. With the endpoints
fixed, all arrows are classified by assignments of the fresh variable symbols
satisfying the equations of their actual written programs. -/
def allHomEquiv (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i)
    {M : (rule (signatureTheory sh.signature)).Category}
    (A : ReferencedPrimitiveModel (signatureRealization P.theory sh.left).reduct M)
    (B : ReferencedPrimitiveModel (signatureRealization Q.theory sh.right).reduct M) :=
  (interpretationData closed w).allHomEquiv A B

/-- The whole native comparison groupoid recovers every referenced change
and all its comparisons for the chosen representative and common model. -/
theorem comparison_readout_isEquivalence (closed : sh.IsSubsignature)
    (w : FixedTranslationWitness (P := P) (Q := Q) sh i)
    (M : (rule (signatureTheory sh.signature)).Category) :
    let I := interpretationData closed w
    (CanonicalPrimitive.SharedPullback.readout I.reference I.target I.agreement M).IsEquivalence :=
  (interpretationData closed w).readout_equivalence M

end SHIGURE.SemanticChanges.NativeCartesian

end
