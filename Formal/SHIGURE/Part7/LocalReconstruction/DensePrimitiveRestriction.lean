import Formal.SHIGURE.Part2.Realizations.SheafStructureMaps
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPredicates
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-! # Primitive restrictions to a dense test site (Theorem 22.2a)

## Implementation notes

The carrier restriction is the continuous pushforward of sheaves along
the inclusion of tests. We restrict relation and domain entries on the
same tests. Their extensions are described by membership after all maps
from those tests. Density proves that no semantic predicate or arrow is
lost. All operations, including the maps on partial domains, are recovered
on Hom by full faithfulness of the carrier restriction.
-/

namespace SHIGURE.Reconstruction.DenseTests

open CategoryTheory Opposite SheafTables

universe u v w v' w'

noncomputable section

variable {C : Type v} [Category.{w} C] {D : Type v'} [Category.{w'} D]
  (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)

section Continuous

variable [Functor.IsContinuous.{u} G J K]

/-- Restriction on sheaves of test sections. -/
abbrev res := G.sheafPushforwardContinuous (Type u) J K

variable {F : Sheaf K (Type u)}

/-- Read a predicate on objects from the smaller site. -/
def predicate (P : SheafPredicate F) : SheafPredicate ((res G J K).obj F) where
  carrier :=
    { obj := fun U => P.carrier.obj (G.op.obj U)
      map := by
        intro U V g x hx
        exact P.carrier.map (G.op.map g) hx }
  isSheaf := (isSheaf_iff_isSheaf_of_type J _).mp ((res G J K).obj P.toSheaf).cond

end Continuous

section Dense

variable [G.IsDenseSubsite J K] {F : Sheaf K (Type u)}

include J in
/-- It suffices to test any section for membership after all restrictions to the site. -/
theorem mem_of_tests (P : SheafPredicate F) {U : Dᵒᵖ} (x : F.val.obj U)
    (h : ∀ V (g : G.obj V ⟶ U.unop), F.val.map g.op x ∈ P.carrier.obj (op (G.obj V))) :
    x ∈ P.carrier.obj U := by
  letI := Functor.IsDenseSubsite.isCoverDense J K G
  apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type K _).mp F.cond)).mp P.isSheaf
  refine K.superset_covering ?_ (G.is_cover_of_isCoverDense K U.unop)
  rintro _ _ ⟨⟨V, g, i, rfl⟩⟩
  change F.val.map (g ≫ i).op x ∈ P.carrier.obj _
  rw [op_comp, FunctorToTypes.map_comp_apply]
  exact P.carrier.map g.op (h V i)

/-- Inclusion of the restricted predicates implies inclusion on all tests. -/
theorem reflect_le {P Q : SheafPredicate F}
    (h : (predicate G J K P).carrier ≤ (predicate G J K Q).carrier) :
    P.carrier ≤ Q.carrier := by
  intro U x hx
  exact mem_of_tests G J K Q x fun V g => h (op V) (P.carrier.map g.op hx)

/-- A section belongs to the extended predicate when every test of it belongs. -/
def testing (P : SheafPredicate ((res G J K).obj F)) : Subfunctor F.val where
  obj U := {x | ∀ V (g : G.obj V ⟶ U.unop), F.val.map g.op x ∈ P.carrier.obj (op V)}
  map := by
    intro U V g x hx W f
    have h := hx W (f ≫ g.unop)
    rw [op_comp, FunctorToTypes.map_comp_apply] at h
    exact h

/-- Locality of the test entries gives a genuine subsheaf on the larger site. -/
def extendPredicate (P : SheafPredicate ((res G J K).obj F)) : SheafPredicate F where
  carrier := testing G J K P
  isSheaf := by
    apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type K _).mp F.cond)).mpr
    intro U x h V g
    apply (Subfunctor.isSheaf_iff _
      ((isSheaf_iff_isSheaf_of_type J _).mp ((res G J K).obj F).cond)).mp P.isSheaf
    refine J.superset_covering ?_ (G.cover_lift J K (K.pullback_stable g h))
    intro W f hf
    have h₀ : F.val.map (𝟙 (G.obj W)).op (F.val.map (G.map f ≫ g).op x) ∈
        P.carrier.obj (op W) := hf W (𝟙 _)
    rw [op_id, FunctorToTypes.map_id_apply, op_comp, FunctorToTypes.map_comp_apply] at h₀
    exact h₀

/-- Recovering the original predicate from all its restricted entries is strict. -/
theorem extend_restrict (P : SheafPredicate F) :
    extendPredicate G J K (predicate G J K P) = P := by
  apply Subtable.predicate_ext
  intro U x
  exact ⟨mem_of_tests G J K P x, fun hx _ f => P.carrier.map f.op hx⟩

/-- On the image tests, extension has exactly the prescribed predicates. -/
theorem restrict_extend [G.Full] (P : SheafPredicate ((res G J K).obj F)) :
    predicate G J K (extendPredicate G J K P) = P := by
  apply Subtable.predicate_ext
  intro U x
  constructor
  · intro h
    have hh : F.val.map (𝟙 (G.obj U.unop)).op x ∈ P.carrier.obj U := h U.unop (𝟙 _)
    rw [op_id, FunctorToTypes.map_id_apply] at hh
    exact hh
  · intro h V f
    obtain ⟨g, rfl⟩ := G.map_surjective f
    exact P.carrier.map g.op h

end Dense

variable {σ : Signature.{u}}

section Continuous

variable [Functor.IsContinuous.{u} G J K]

/-- Restrict every sort, operation, domain, relation and quantity to the site. -/
def obj (A : SheafStructure σ K) : SheafStructure σ J where
  carrier s := (res G J K).obj (A.carrier s)
  total f := (res G J K).map (A.total f)
  relation r := predicate G J K (A.relation r)
  partialDomain p := predicate G J K (A.partialDomain p)
  partialValue p := (res G J K).map (A.partialValue p)
  quantity q := (res G J K).map (A.quantity q)

/-- Restricting arbitrary, possibly noninvertible, structure maps. -/
def arrow {A B : SheafStructure σ K} (f : A ⟶ B) : obj G J K A ⟶ obj G J K B where
  onSort s := (res G J K).map (f.onSort s)
  preservesTotal t := congrArg (res G J K).map (f.preservesTotal t)
  preservesRelation r := fun U _ h => f.preservesRelation r (G.op.obj U) h
  preservesDomain p := fun U _ h => f.preservesDomain p (G.op.obj U) h
  preservesPartial p := congrArg (res G J K).map (f.preservesPartial p)
  preservesQuantity q := congrArg (res G J K).map (f.preservesQuantity q)

/-- The functor on structures, retaining all the primitive data. -/
def restriction (σ : Signature.{u}) : SheafStructure σ K ⥤ SheafStructure σ J where
  obj := obj G J K
  map := arrow G J K
  map_id _ := SheafStructure.Hom.ext rfl
  map_comp _ _ := SheafStructure.Hom.ext rfl

end Continuous

variable [G.IsDenseSubsite J K]

/-- Density recovers equality of arrows at once from equality on each test. -/
theorem restriction_injective {A B : SheafStructure σ K} {f g : A ⟶ B}
    (h : arrow G J K f = arrow G J K g) : f = g :=
  SheafStructure.Hom.ext (funext fun s =>
    (res G J K).map_injective (congrArg (fun t => t.onSort s) h))

/-- All maps on the test site lift. In the partial case, lift the domain
implication first and then reflect the equality of the two maps defined there. -/
theorem restriction_surjective {A B : SheafStructure σ K} (f : obj G J K A ⟶ obj G J K B) :
    ∃ g : A ⟶ B, arrow G J K g = f := by
  let d : ∀ s, A.carrier s ⟶ B.carrier s := fun s => (res G J K).preimage (f.onSort s)
  have hd : f.onSort = fun s => (res G J K).map (d s) :=
    funext fun s => ((res G J K).map_preimage (f.onSort s)).symm
  clear_value d
  change SheafStructure.Hom _ _ at f
  rcases f with ⟨a, ht, hr, hp, hv, hq⟩
  change a = _ at hd
  subst a
  refine ⟨⟨d, ?_, ?_, ?_, ?_, ?_⟩, SheafStructure.Hom.ext rfl⟩
  · intro t
    exact (res G J K).map_injective (ht t)
  · intro r
    apply reflect_le G J K
    exact hr r
  · intro p
    apply reflect_le G J K
    exact hp p
  · intro p
    exact (res G J K).map_injective (hv p)
  · intro q
    exact (res G J K).map_injective (hq q)

/-- Theorem 22.2a on all primitive Hom sets after extension from the dense site. -/
def restrictionFullyFaithful (σ : Signature.{u}) : (restriction G J K σ).FullyFaithful where
  preimage f := (restriction_surjective G J K f).choose
  map_preimage f := (restriction_surjective G J K f).choose_spec
  preimage_map f := restriction_injective G J K
    (restriction_surjective G J K (arrow G J K f)).choose_spec

end

end SHIGURE.Reconstruction.DenseTests
