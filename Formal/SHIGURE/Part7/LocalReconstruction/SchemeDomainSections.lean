import Formal.SHIGURE.Part2.Families.SchemeLawRestriction
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverRestriction
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainMembership
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainPullback

/-! # Flat pullback of domain and graph sections in Theorem 22.2a(1)

## Implementation notes

Use the adjunction unit followed by restriction to pull a section to
any open inside the inverse image. The comparison of Setting 10.1 then
identifies its target with the tensor of the pulled carriers. Applying
this comparison to arbitrary sections avoids a generation assumption
on non-affine opens. The domain comparison uses the unary tensor unit
and supplies one section for both the input and the partial value.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies Opposite
open SHIGURE.TensorDomains (expanded inputs Slot inclusion value LinearArrow)

variable {X Y : Scheme.{u}} {σ : Signature.{u}} (f : Y ⟶ X)

/-- Naturality of `pullbackSection` for the inclusion and value maps
of Setting 10.1 follows from naturality of the unit and restriction. -/
theorem section_naturality {M N : X.Modules} (q : M ⟶ N)
    (U : X.Opens) (V : Y.Opens) (inside : V ≤ f ⁻¹ᵁ U) (x : M.val.obj (op U)) :
    ((Scheme.Modules.pullback f).map q).app V (pullbackSection f M U V inside x) =
      pullbackSection f N U V inside (q.app U x) := by
  have h := congrArg (fun m => m.app U x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q)
  exact (PresheafOfModules.naturality_apply ((Scheme.Modules.pullback f).map q).val
    (homOfLE inside).op (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U x)).trans
      (congrArg (((Scheme.Modules.pullback f).obj N).presheaf.map (homOfLE inside).op) h.symm)

variable [Flat f] (A : Tables X σ)

/-- The inverse of `pullComparison` compares the two presentations of
the pulled domain by an actual arrow of Setting 10.1. -/
private def pullSectionArrow :
    LinearArrow ((DomainCover.pull σ f).obj ((assembly X σ).obj A))
      ((assembly Y σ).obj ((pullback f).obj A)) :=
  SHIGURE.TensorDomains.read ((pullComparison f).inv.app A)

/-- The inverse of `pullComparison` retains the actual sections on
every carrier, including the auxiliary sorts of Setting 10.1. -/
private theorem section_sort (s : (expanded σ).SortType) (V : Y.Opens)
    (y : ((Scheme.Modules.pullback f).obj (modules A.obj.carrier s)).val.obj (op V)) :
    (((pullComparison f).inv.app A).hom.hom.onSort s).app V y = y :=
  (congrArg (fun m => m.app V y) (TensorTables.comparison_inv_onSort f A.obj s)).trans
    (ModuleSheaf.cast_apply (ModuleSheaf.assemble_read _).symm V y y HEq.rfl)

variable (U : X.Opens) (V : Y.Opens) (inside : V ≤ f ⁻¹ᵁ U)

/-- Transport an input section of a relation or partial operation through
the ordered tensor comparison and the actual table comparison. -/
def pullSectionInput (d : Slot σ) (x : (tensor A.obj (inputs σ d)).val.obj (op U)) :
    (tensor ((pullback f).obj A).obj (inputs σ d)).val.obj (op V) :=
  (tensorModulesMap (pullSectionArrow f A).base.hom.onSort (inputs σ d)).app V
    ((DomainCover.inputsIso f A.obj.assemble d).hom.app V
      (pullbackSection f (tensor A.obj (inputs σ d)) U V inside x))

/-- Transport a domain section through the comparison shared by
the inclusion and the value map of Setting 10.1. -/
def pullSectionDomain (d : Slot σ) (z : (witnesses A.obj d).val.obj (op U)) :
    (witnesses ((pullback f).obj A).obj d).val.obj (op V) :=
  ((pullSectionArrow f A).onDomain d).app V
    ((DomainCover.domainIso f A.obj.assemble d).hom.app V
      (pullbackSection f (witnesses A.obj d) U V inside z))

/-- The comparison in `pullSectionInput` is the ordered tensor of the
individual inverse carrier comparisons, for any written list of inputs. -/
theorem section_input (d : Slot σ) (x : (tensor A.obj (inputs σ d)).val.obj (op U)) :
    pullSectionInput f A U V inside d x =
      (tensorModulesMap (fun s : σ.SortType =>
        (ModuleSheaf.comparison f (A.obj.carrier (.inl s))).inv) (inputs σ d)).app V
        ((DomainCover.inputsIso f A.obj.assemble d).hom.app V
          (pullbackSection f (tensor A.obj (inputs σ d)) U V inside x)) := by
  have h : (pullSectionArrow f A).base.hom.onSort =
      fun s => (ModuleSheaf.comparison f (A.obj.carrier (.inl s))).inv :=
    funext fun s => TensorTables.comparison_inv_onSort f A.obj (.inl s)
  exact congrArg (fun m => (tensorModulesMap m (inputs σ d)).app V
    ((DomainCover.inputsIso f A.obj.assemble d).hom.app V
      (pullbackSection f (tensor A.obj (inputs σ d)) U V inside x))) h

/-- On the witness sort, `pullSectionDomain` retains exactly the section
obtained by the unary comparison of Setting 10.1. -/
theorem section_domain (d : Slot σ) (z : (witnesses A.obj d).val.obj (op U)) :
    pullSectionDomain f A U V inside d z =
      (DomainCover.domainIso f A.obj.assemble d).hom.app V
        (pullbackSection f (witnesses A.obj d) U V inside z) :=
  section_sort f A (.inr (.inr d)) V _

/-- The inclusion of `pullSectionDomain` is precisely the image under
`pullSectionInput` of the original section in the tensor sheaf. -/
theorem section_inclusion (d : Slot σ) (z : (witnesses A.obj d).val.obj (op U)) :
    (inclusion ((assembly Y σ).obj ((pullback f).obj A)) d).app V
        (pullSectionDomain f A U V inside d z) =
      pullSectionInput f A U V inside d ((inclusion ((assembly X σ).obj A) d).app U z) := by
  let w := pullbackSection f (witnesses A.obj d) U V inside z
  have h := congrArg (fun m => m.app V w) (DomainCover.pull_inclusion f ((assembly X σ).obj A) d)
  have k := section_naturality f (inclusion ((assembly X σ).obj A) d) U V inside z
  exact (congrArg (fun m => m.app V ((DomainCover.domainIso f A.obj.assemble d).hom.app V w))
    ((pullSectionArrow f A).comm d)).trans
    (congrArg ((tensorModulesMap (pullSectionArrow f A).base.hom.onSort (inputs σ d)).app V)
      (h.trans (congrArg ((DomainCover.inputsIso f A.obj.assemble d).hom.app V) k)))

/-- Evaluating the partial operation on `pullSectionDomain` gives the
pullback of its original value on this open. -/
theorem section_value (p : σ.Partial) (z : (witnesses A.obj (.inr p)).val.obj (op U)) :
    (value ((assembly Y σ).obj ((pullback f).obj A)).obj p).app V
        (pullSectionDomain f A U V inside (.inr p) z) =
      pullbackSection f (modules A.obj.carrier (.inl (σ.partialArity p).output)) U V inside
        ((value A.obj.assemble p).app U z) := by
  let w := pullbackSection f (witnesses A.obj (.inr p)) U V inside z
  have h := congrArg (fun m => m.app V w) (DomainCover.pull_value f ((assembly X σ).obj A) p)
  have k := section_naturality f (value A.obj.assemble p) U V inside z
  exact (congrArg (fun m => m.app V ((DomainCover.domainIso f A.obj.assemble (.inr p)).hom.app V w))
    ((pullSectionArrow f A).preserves p)).trans
    ((section_sort f A (.inl (σ.partialArity p).output) V _).trans (h.trans k))

/-- In Theorem 22.2a(1), flat change of scheme transports membership in
each designated submodule to every open inside the inverse image. -/
theorem section_member (d : Slot σ) {x : (tensor A.obj (inputs σ d)).val.obj (op U)}
    (h : Member A.obj d U x) :
    Member ((pullback f).obj A).obj d V (pullSectionInput f A U V inside d x) := by
  obtain ⟨z, rfl⟩ := (member_iff A d U x).mp h
  exact (member_iff _ d V _).mpr ⟨pullSectionDomain f A U V inside d z,
    section_inclusion f A U V inside d z⟩

/-- In Theorem 22.2a(1), the pulled graph contains the transported input
and the actual pulled value, both obtained from the same domain section. -/
theorem section_graph (p : σ.Partial)
    {x : (tensor A.obj (inputs σ (.inr p))).val.obj (op U)}
    {y : (modules A.obj.carrier (.inl (σ.partialArity p).output)).val.obj (op U)}
    (h : Graph A.obj p U x y) :
    Graph ((pullback f).obj A).obj p V (pullSectionInput f A U V inside (.inr p) x)
      (pullbackSection f (modules A.obj.carrier (.inl (σ.partialArity p).output)) U V inside y) := by
  obtain ⟨z, rfl, rfl⟩ := (graph_iff A p U x y).mp h
  exact (graph_iff _ p V _ _).mpr ⟨pullSectionDomain f A U V inside (.inr p) z,
    section_inclusion f A U V inside (.inr p) z, section_value f A U V inside p z⟩

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
