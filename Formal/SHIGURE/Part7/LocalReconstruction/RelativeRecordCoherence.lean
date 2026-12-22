import Formal.SHIGURE.Part7.LocalReconstruction.RelativePrimitiveFamilies

/-! # The comparison arrows of moving record tables (Setting 22.4)

## Implementation notes

The comparison in Theorem 22.5 uses the actual transport of Construction 20.5.
A round trip through the primitive fields changes a name by an equality.
We keep its equality arrow explicit since an arbitrary isomorphism between
the same endpoints could change the witnesses of the record. At an identity
input arrow this correction occurs at the output. For a composite it occurs
at the intermediate record, before applying the second transport.
-/

noncomputable section

universe b h v u w m r z n l

namespace SHIGURE.Reconstruction.Relative.RuleFamily

open CategoryTheory ConstrainedChanges SolutionFamily

variable {U : Type b} [Category.{h} U]
  {S : RuleShape.{r}} {H : U → RuleData.{r,u} S}
  [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  {Q : ∀ a, AdmissibleData (H a)} (T : RuleRecordTransport Q)
  {M : Pseudofunctor (LocallyDiscrete U) Cat.{w,m}}
  (B : FamilyComparison (semanticRuleFamily T) M)
  (point : FamilyComparison (terminalGroupoidFamily (B := U)) M)
  (d : ∀ a, RuleFields.{r,u,v,z} (H a))
  (models : ∀ a : U, Row.{m,w,n,l} (M.obj ⟨a⟩))

local notation "P" => fromFields T B point d models

attribute [local instance] rawAnswers viewAnswers

/-- The unit of the record reading in `fromFields` uses the exact recovery
of the given native name, including its parameters and witnesses. -/
theorem record_unit (a : U) (x : AdmissibleGroupoid (H a) (Q a)) :
    ((P).record a).unitIso.hom.app x = eqToHom (ObjectProperty.FullSubcategory.ext
      (((d a).labels.data S.outputType).symm_apply_apply x.obj).symm) :=
  eqToHom_app (@Labels.restrict_reverse S (H a) _ (Q a) (d a).labels _ (d a).reading
    (fun _ => rfl) (d a).readingIsEquivalence.full (d a).readingIsEquivalence.faithful).symm x

/-- The counit of the record reading in `fromFields` returns each local table
to its own name even when other tables are isomorphic to it. -/
theorem record_counit (a : U) (x : (P).records a) :
    ((P).record a).counitIso.hom.app x = eqToHom (ObjectProperty.FullSubcategory.ext
      (((d a).labels.data S.outputType).apply_symm_apply x.obj)) :=
  eqToHom_app (@Labels.reverse_restrict S (H a) _ (Q a) (d a).labels _ (d a).reading
    (fun _ => rfl) (d a).readingIsEquivalence.full (d a).readingIsEquivalence.faithful) x

/-- The comparison on records used by the movement of solutions in Theorem 22.5
is equality transport along the recovered source name, for every input arrow. -/
theorem recordReading_naturality {a b : U} (τ : a ⟶ b)
    (x : AdmissibleGroupoid (H a) (Q a)) :
    ∃ h : ((P).record b).functor.obj (((semanticRuleFamily T).map τ.toLoc).toFunctor.obj x) =
        ((P).localRecords.changes.map τ.toLoc).toFunctor.obj (((P).record a).functor.obj x),
      ((P).recordReading.naturality τ).hom.app x = eqToHom h := by
  let F := ((semanticRuleFamily T).map τ.toLoc).toFunctor ⋙ ((P).record b).functor
  have h := congrArg F.map (record_unit T B point d models a x)
  exact ⟨_, h.trans (eqToHom_map F _)⟩

/-- In the reverse square for `fromFields`, the comparison used to transport
the mark is the equality on the assembled target of the input arrow. -/
theorem recordAssembly_naturality {a b : U} (τ : a ⟶ b) (x : (P).records a) :
    ∃ h : ((P).record b).inverse.obj (((P).localRecords.changes.map τ.toLoc).toFunctor.obj x) =
        ((semanticRuleFamily T).map τ.toLoc).toFunctor.obj (((P).record a).inverse.obj x),
      ((P).recordAssembly.naturality τ).hom.app x = eqToHom h := by
  let y := ((semanticRuleFamily T).map τ.toLoc).toFunctor.obj (((P).record a).inverse.obj x)
  exact ⟨_, eqToHom_app (@Labels.restrict_reverse S (H b) _ (Q b) (d b).labels _ (d b).reading
    (fun _ => rfl) (d b).readingIsEquivalence.full (d b).readingIsEquivalence.faithful) y⟩

/-- The identity comparison in the local pseudofunctor of `fromFields` reads
the supplied unit of the moving rule and returns to the same table. -/
theorem record_mapId (a : U) (x : (P).records a) :
    (((P).localRecords.changes.mapId ⟨a⟩).hom.toNatTrans.app x).hom =
      (d a).reading.map ((T.unit a).hom.app ((d a).assembly.obj x.obj)) ≫
        eqToHom (((d a).labels.data S.outputType).apply_symm_apply x.obj) := by
  have h := congrArg (fun f => f.hom) (record_counit T B point d models a x)
  exact congrArg (fun f => (d a).reading.map ((T.unit a).hom.app
    ((d a).assembly.obj x.obj)) ≫ f) (h.trans (ObjectProperty.eqToHom_hom _))

/-- The compositor in the local pseudofunctor of `fromFields` reads the
specified comparison of the two transports. The intermediate name is
recovered inside the second transport, even for noninvertible input arrows. -/
theorem record_mapComp {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c) (x : (P).records a) :
    (((P).localRecords.changes.mapComp τ.toLoc σ.toLoc).hom.toNatTrans.app x).hom =
      (d c).reading.map ((T.comp τ σ).hom.app ((d a).assembly.obj x.obj)) ≫
        eqToHom (congrArg (T.map σ ⋙ (d c).reading).obj
          (((d b).labels.data S.outputType).symm_apply_apply
            ((T.map τ).obj ((d a).assembly.obj x.obj))).symm) := by
  let y := ((semanticRuleFamily T).map τ.toLoc).toFunctor.obj (((P).record a).inverse.obj x)
  have h := congrArg (fun f => f.hom) (record_unit T B point d models b y)
  let F := T.map σ ⋙ (d c).reading
  have k := (congrArg F.map (h.trans (ObjectProperty.eqToHom_hom _))).trans (eqToHom_map F _)
  refine ((d c).reading.map_comp ((T.comp τ σ).hom.app ((d a).assembly.obj x.obj))
    ((T.map σ).map (((P).record b).unitIso.hom.app y).hom)).trans ?_
  exact congrArg (fun f => (d c).reading.map ((T.comp τ σ).hom.app
    ((d a).assembly.obj x.obj)) ≫ f) k

end SHIGURE.Reconstruction.Relative.RuleFamily
