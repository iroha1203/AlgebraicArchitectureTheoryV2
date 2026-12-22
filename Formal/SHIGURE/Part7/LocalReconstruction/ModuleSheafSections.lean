import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTables

/-! # Reconstructing the sheaf on an arbitrary scheme (Theorem 22.2a)

## Implementation notes

Restriction maps are linear after restricting the scalars in their targets.
This is exactly the input required by the category of presheaves of modules.
The unique gluing test for the raw outputs then gives the sheaf condition on
the resulting abelian presheaf. Both carrier sets and restriction functions
are recovered on each open, even when there is no global basis.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite FunctionGraph ModuleGraphs

variable {X : Scheme.{u}}

/-- The restriction graph as a linear map over the ring on the larger open. -/
def Table.restrict (A : Table X) {U V : X.Opens} (i : U ⟶ V) :
    (A.localData V).assemble ⟶
      (ModuleCat.restrictScalars (X.presheaf.map i.op).hom).obj (A.localData U).assemble :=
  ModuleCat.ofHom (X := (A.localData V).assemble)
    (Y := (ModuleCat.restrictScalars (X.presheaf.map i.op).hom).obj (A.localData U).assemble)
    { toFun := value (A.res i)
      map_add' := A.add i
      map_smul' := A.smul i }

/-- Assemble all mode 1 carriers and all the restrictions. -/
def Table.presheaf (A : Table X) : X.PresheafOfModules where
  obj U := (A.localData U.unop).assemble
  map i := A.restrict i.unop
  map_id U := ModuleCat.hom_ext (LinearMap.ext (A.identity U.unop))
  map_comp i j := ModuleCat.hom_ext (LinearMap.ext (A.compose j.unop i.unop))

/-- The reconstructed object is a module sheaf on the original scheme. -/
def assemble (A : Table X) : X.Modules :=
  ⟨A.presheaf, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (X := X) A.presheaf.presheaf).mpr (@Table.glue X A)⟩

/-- A restriction entry is exactly the corresponding equation in the
assembled sheaf. -/
theorem restriction_iff (A : Table X) {U V : X.Opens} (i : U ⟶ V)
    (x : A.carrier V) (y : A.carrier U) :
    (A.res i).graph () x y ↔ (assemble A).presheaf.map i.op x = y :=
  mem_iff _ _ _

/-- On an open set, the original module equations give the assembled
sections, independently of any other open set. -/
theorem sections_assemble (A : Table X) (U : X.Opens) :
    sections (assemble A) U = (A.localData U).assemble := rfl

/-- The operation and restriction tables determine the whole object. -/
theorem table_ext (A B : Table X) (hc : A.carrier = B.carrier)
    (ho : HEq A.ops B.ops) (hr : HEq (@Table.res X A) (@Table.res X B)) :
    A = B := by
  cases A with
  | mk a o v r _ _ _ _ _ =>
    cases B with
    | mk b p w s _ _ _ _ _ =>
      change a = b at hc
      subst b
      change HEq o p at ho
      change HEq (@r) (@s) at hr
      have he := eq_of_heq ho
      have hf := eq_of_heq hr
      subst p s
      rfl

/-- All the finite operation and restriction entries survive assembly. -/
theorem read_assemble (A : Table X) : read (assemble A) = A := by
  refine table_ext _ _ rfl ?_ ?_
  · exact heq_of_eq (funext fun U => Data.read_assemble (A.valid U))
  · apply heq_of_eq
    funext U V i
    exact ofFun_value (A.res i)

/-- Equality on the section modules and on the underlying restriction
functions determines a presheaf of modules. -/
private theorem presheaf_ext {P Q : X.PresheafOfModules}
    (obj : ∀ U, P.obj U = Q.obj U)
    (maps : ∀ {U V} (i : U ⟶ V), HEq (fun x => P.map i x) (fun x => Q.map i x)) :
    P = Q := by
  cases P with
  | mk a p _ _ =>
    cases Q with
    | mk b q _ _ =>
      change ∀ U, a U = b U at obj
      have h := funext obj
      subst b
      have e : @p = @q := by
        funext U V i
        exact ModuleCat.hom_ext (LinearMap.ext (congrFun (eq_of_heq (maps i))))
      subst q
      rfl

/-- The sheaf condition is a property of the recovered presheaf. -/
private theorem sheaf_ext (M N : X.Modules) (h : M.val = N.val) : M = N := by
  cases M with
  | mk a _ =>
    cases N with
    | mk b _ =>
      change a = b at h
      subst b
      rfl

/-- Reading and assembling recover the original module sheaf exactly. -/
theorem assemble_read (M : X.Modules) : assemble (read M) = M := by
  apply sheaf_ext
  apply presheaf_ext (X := X)
  · exact fun U => Data.assemble_read (sections M U.unop)
  · intro U V i
    exact heq_of_eq (funext (value_ofFun (M.presheaf.map i)))

end SHIGURE.Reconstruction.ModuleSheaf
