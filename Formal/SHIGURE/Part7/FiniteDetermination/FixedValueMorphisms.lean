import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueActions
import Formal.SHIGURE.Part7.LocalReconstruction.FixedReconstruction

/-! # Fixed data and all finite state maps (Theorem 23.2)

## Implementation notes

Begin with the primitive state maps over the prescribed translation
and check their values on the fixed sorts. For an endomorphism of
the type label over the identity interpretation, compare the result
with the actual morphisms of Definition 2.2. We use the proved equality
of the identity pullback and the identity functor, so no definitional
assumption on the pullback of predicates or partial domains is needed.
The graph comparison of Theorem 22.2 then applies to these restricted
Hom sets with both endpoints unchanged.
-/

universe u v w t

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Reconstruction

namespace Inventory

variable {T : Theory.{u}} (d : Inventory T) (a b : d.Lawful)

/-- The whole identity-translation Hom, prior to the fixed-value test. -/
noncomputable def identityMaps :
    d.Maps d (Interpretation.identity T) a.val b.val ≃ (d.native a ⟶ d.native b) :=
  (d.homEquiv d (Interpretation.identity T) a b).trans
    ((Iso.refl _).homCongr (eqToIso (congrArg (fun F : Model T ⥤ Model T => F.obj (d.native b))
      (Interpretation.pullback_identity T))))

/-- The comparison with the identity pullback leaves each entry unchanged. -/
theorem identityMaps_apply (f : d.Maps d (Interpretation.identity T) a.val b.val)
    (s : T.signature.SortType) (z : d.frame.carrier s) :
    (d.identityMaps a b f).hom.onSort s z = f.val s z := by
  let h := congrArg (fun F : Model T ⥤ Model T => F.obj (d.native b))
    (Interpretation.pullback_identity T)
  change (𝟙 (d.native a) ≫ d.homEquiv d (Interpretation.identity T) a b f ≫
    eqToHom h).hom.onSort s z = _
  rw [Category.id_comp, Model.comp_apply, Model.eqToHom_apply]
  rfl

variable {σ : Signature.{u}} {n : Subsignature σ T.signature} {M : Structure σ}

/-- Attach the checked fixed reduct to a lawful table. -/
def fixedObject (ha : n.val.restrict a.val.model = M) : FixedModel T n M :=
  ⟨d.native a, ha⟩

/-- The defining condition of the wide subcategory supplies exactly its morphisms. -/
def fixedMaps (A B : FixedModel T n M) :
    {f : A.model ⟶ B.model // FixedModel.FixesCarriers A B f} ≃ (A ⟶ B) where
  toFun f := FixedModel.Hom.mk f.val f.property
  invFun f := ⟨FixedModel.Hom.modelHom f, FixedModel.Hom.fixes f⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Inventory

namespace ValueNames

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
  (d : ValueNames.{u,v,w,t} L) (i j : I)
  (τ : Interpretation (L.theory i) (L.theory j))
  (a : (L.input i).Lawful) (b : (L.input j).Lawful)

/-- The state tables passing primitive preservation and the fixed-value condition. -/
abbrev Maps :=
  {f : (L.input i).Maps (L.input j) τ a.val b.val //
    d.Keeps i j ((L.input i).act (L.input j) τ f.val)}

/-- All state tables above the given translation, discarding exactly the
failures at the designated value sorts after the primitive checks. -/
def maps : Enumeration (d.Maps i j τ a b) :=
  select ((L.input i).maps (L.input j) τ a.val b.val)
    (fun f => d.test i j ((L.input i).act (L.input j) τ f.val)) (fun _ => d.test_iff i j _)

/-- The same restriction directly on arbitrary type-changing semantic arrows. -/
noncomputable def overEquiv :
    d.Maps i j τ a b ≃
      {g : (L.input i).Over (L.input j) τ a b // d.Keeps i j (Total.action g.val)} :=
  ((L.input i).totalHomEquiv (L.input j) τ a b).subtypeEquiv fun f => by
    rw [(L.input i).act_eq (L.input j) τ a b f]

variable {σ : Signature.{u}} (n : Subsignature σ (L.theory i).signature)
  (M : Structure σ) (h : (L.input i).frame.fixed = Set.range n.val.onSort)
  (x y : (L.input i).Lawful)
  (hx : n.val.restrict x.val.model = M) (hy : n.val.restrict y.val.model = M)

include h in
/-- On a fixed reduct, preserving names for the identity translation is precisely
the transport of the identity required by Definition 2.2 at every fixed sort. -/
theorem fixes_iff
    (f : (L.input i).Maps (L.input i) (Interpretation.identity _) x.val y.val) :
    d.Keeps i i ((L.input i).act (L.input i) (Interpretation.identity _) f.val) ↔
      FixedModel.FixesCarriers ((L.input i).fixedObject x hx) ((L.input i).fixedObject y hy)
        ((L.input i).identityMaps x y f) := by
  rw [d.keeps_self_iff, h]
  constructor
  · intro hf s z
    have he := hf ⟨n.val.onSort s,z⟩ ⟨s,rfl⟩
    change ((L.input i).identityMaps x y f).hom.onSort (n.val.onSort s) z = _
    rw [Inventory.identityMaps_apply]
    exact eq_of_heq (Sigma.mk.inj he).2
  · rintro hf ⟨s,z⟩ ⟨k,rfl⟩
    have he := hf k z
    change ((L.input i).identityMaps x y f).hom.onSort (n.val.onSort k) z = z at he
    rw [Inventory.identityMaps_apply] at he
    exact congrArg (Sigma.mk (n.val.onSort k)) he

/-- Exact correspondence of the finite result with all native fixed-model maps. -/
noncomputable def fixedHomEquiv (h : (L.input i).frame.fixed = Set.range n.val.onSort) :
    d.Maps i i (Interpretation.identity _) x y ≃
      ((L.input i).fixedObject x hx ⟶ (L.input i).fixedObject y hy) :=
  (((L.input i).identityMaps x y).subtypeEquiv (d.fixes_iff i n M h x y hx hy)).trans
    (Inventory.fixedMaps ((L.input i).fixedObject x hx) ((L.input i).fixedObject y hy))

include h in
/-- Every fixed-model comparison is represented at the specified endpoints,
and the representative has exactly the given state entries. -/
theorem fixed_map_mem (g : (L.input i).fixedObject x hx ⟶ (L.input i).fixedObject y hy) :
    ∃ f ∈ (d.maps i i (Interpretation.identity _) x y).values,
      ∀ s z, f.val.val s z = (FixedModel.Hom.modelHom g).hom.onSort s z := by
  obtain ⟨f,rfl⟩ := (d.fixedHomEquiv i n M x y hx hy h).surjective g
  exact ⟨f, (d.maps i i _ x y).complete f,
    fun s z => ((L.input i).identityMaps_apply x y f.val s z).symm⟩

/-- Fixed-model reconstruction via the graph Hom of Theorem 22.2,
with the diagonal imposed on the same sorts in the table category. -/
noncomputable def fixedLocalEquiv (h : (L.input i).frame.fixed = Set.range n.val.onSort) :
    d.Maps i i (Interpretation.identity _) x y ≃
      (Fixed.read ((L.input i).fixedObject x hx) ⟶ Fixed.read ((L.input i).fixedObject y hy)) :=
  (d.fixedHomEquiv i n M x y hx hy h).trans (Fixed.homEquiv _ _)

end ValueNames

end SHIGURE.FiniteDetermination.Search
