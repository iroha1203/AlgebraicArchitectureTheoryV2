import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainMaps
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoQuotient

/-! # Extending forward comparisons without chosen maps on witnesses

## Implementation notes

The local arrow criterion tests only the original carriers. The map on
each domain is forced by its inclusion into the input tensor. Vanishing
in the cokernel constructs this map on the whole sheaf from pointwise
membership. Graph preservation then gives the value square on the same
map by injectivity. No reflection of a relation or a graph is used.
-/

noncomputable section
universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies Opposite
open SHIGURE.TensorDomains (Slot inputs original inclusion value LinearArrow)

variable {X : Scheme.{u}} {σ : Signature.{u}}

/-- The comparisons on the original sorts, operations and quantities.
There is no map of witnesses in these data. -/
abbrev CarrierMap (A B : Tables X σ) :=
  original ((assembly X σ).obj A).obj ⟶ original ((assembly X σ).obj B).obj

variable {A B : Tables X σ}

/-- The two forward tests of Theorem 22.2a(1) on the original linear maps. -/
def Preserves (m : CarrierMap A B) : Prop :=
  (∀ d U x, Member A.obj d U x →
    Member B.obj d U ((tensorModulesMap m.hom.onSort (inputs σ d)).app U x)) ∧
  (∀ p U x y, Graph A.obj p U x y →
    Graph B.obj p U ((tensorModulesMap m.hom.onSort (inputs σ (.inr p))).app U x)
      ((m.hom.onSort (σ.partialArity p).output).app U y))

/-- A forward comparison determines a factor through each domain sheaf. -/
theorem factor_of_preserves (m : CarrierMap A B) (h : Preserves m) (d : Slot σ) :
    ∃ g, g ≫ inclusion ((assembly X σ).obj B) d =
      inclusion ((assembly X σ).obj A) d ≫ tensorModulesMap m.hom.onSort (inputs σ d) := by
  apply (TensorMono.factor_iff _ _).mpr
  apply Scheme.Modules.hom_ext
  intro U
  ext z
  let i := inclusion ((assembly X σ).obj A) d
  let j := inclusion ((assembly X σ).obj B) d
  let T := tensorModulesMap m.hom.onSort (inputs σ d)
  obtain ⟨w, hw⟩ := (member_iff B d U _).mp
    (h.1 d U (i.app U z) ((member_iff A d U _).mpr ⟨z, rfl⟩))
  change (cokernel.π j).app U (T.app U (i.app U z)) = 0
  rw [← hw]
  exact congrArg (fun t => t.app U w) (cokernel.condition j)

/-- A graph forces preservation of the value by any factor of the
input map. Its witness agrees with the factor on every section. -/
theorem value_of_factor (m : CarrierMap A B) (h : Preserves m) (p : σ.Partial)
    {g : witnesses A.obj (.inr p) ⟶ witnesses B.obj (.inr p)}
    (e : g ≫ inclusion ((assembly X σ).obj B) (.inr p) =
      inclusion ((assembly X σ).obj A) (.inr p) ≫ tensorModulesMap m.hom.onSort (inputs σ (.inr p))) :
    g ≫ value ((assembly X σ).obj B).obj p =
      value ((assembly X σ).obj A).obj p ≫ m.hom.onSort (σ.partialArity p).output := by
  apply Scheme.Modules.hom_ext
  intro U
  ext z
  let i := inclusion ((assembly X σ).obj A) (.inr p)
  let v := value ((assembly X σ).obj A).obj p
  obtain ⟨w, hw, hv⟩ := (graph_iff B p U _ _).mp
    (h.2 p U (i.app U z) (v.app U z) ((graph_iff A p U _ _).mpr ⟨z, rfl, rfl⟩))
  have ez := congrArg (fun t => t.app U z) e
  have ew : w = g.app U z :=
    TensorMono.sections_injective (inclusion ((assembly X σ).obj B) (.inr p)) U (hw.trans ez.symm)
  subst w
  exact hv

/-- On the actual linear arrows of Part 4 the two pointwise tests are
necessary and sufficient for extending the carrier comparison. -/
theorem preserves_iff (m : CarrierMap A B) :
    Preserves m ↔ ∃ f : LinearArrow ((assembly X σ).obj A) ((assembly X σ).obj B), f.base = m := by
  constructor
  · intro h
    choose g hg using factor_of_preserves m h
    exact ⟨⟨m, g, hg, fun p => value_of_factor m h p (hg _)⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := (linearEquiv A B).surjective f
    exact ⟨fun d U _ => map_member g d U, fun p U _ _ => map_graph g p U⟩

/-- The original carrier maps determine the full table comparison uniquely. -/
theorem forward_iff (m : CarrierMap A B) :
    Preserves m ↔ ∃! f : A ⟶ B, (linearEquiv A B f).base = m := by
  rw [preserves_iff]
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := (linearEquiv A B).surjective f
    exact ⟨g, rfl, fun k hk => (linearEquiv A B).injective (LinearArrow.ext hk)⟩
  · rintro ⟨g, e, _⟩
    exact ⟨linearEquiv A B g, e⟩

/-- Formula (22.2) in terms of just the original linear maps and forward
membership and graph tests, with no additional fields on auxiliary sorts. -/
def forwardEquiv (A B : Tables X σ) : (A ⟶ B) ≃ {m : CarrierMap A B // Preserves m} :=
  Equiv.ofBijective (fun f => ⟨(linearEquiv A B f).base,
    (preserves_iff _).mpr ⟨linearEquiv A B f, rfl⟩⟩)
    ⟨fun _ _ h => (linearEquiv A B).injective (LinearArrow.ext (congrArg Subtype.val h)),
     fun m => ((forward_iff m.val).mp m.property).exists.imp fun _ => Subtype.ext⟩

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
