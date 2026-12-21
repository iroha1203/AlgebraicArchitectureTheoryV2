import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTables
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Comparing the two image factorizations

Theorem 23.9 uses epimorphisms of module sheaves and locally split
observations. One recovers the carrier isomorphisms from the unshifted
maps and compatibility with the operations from the shifted maps.

## Implementation notes

For a local test we allow any open immersion through each point. This
also covers the affine charts used to compute the images in Theorem
23.10. Equality after restriction implies equality of the actual
sheaf maps by separation on germs.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u v w z

section Category

variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]

/-- Transfer an equality of maps along a natural isomorphism of functors. -/
theorem map_eq_of_natIso {F G : C ⥤ D} (e : F ≅ G) {M N : C} {f g : M ⟶ N}
    (h : F.map f = F.map g) : G.map f = G.map g := by
  apply (cancel_epi (e.hom.app M)).1
  rw [← e.hom.naturality f, ← e.hom.naturality g, h]

/-- Two epi-mono factorizations of the same map identify their middle objects.
The comparison intertwines both the quotient and the inclusion. -/
theorem compare_image_factors {A : Type u} [Category.{v} A] [Abelian A]
    {P Q E E' : A} (r : P ⟶ E) (o : E ⟶ Q) (r' : P ⟶ E') (o' : E' ⟶ Q)
    [Epi r] [Mono o] [Epi r'] [Mono o'] (h : r ≫ o = r' ≫ o') :
    ∃ e : E ≅ E', r ≫ e.hom = r' ∧ e.hom ≫ o' = o := by
  let F : StrongEpiMonoFactorisation (r ≫ o) :=
    { I := E, e := r, m := o, fac := rfl, e_strong_epi := strongEpi_of_epi _ }
  let G : StrongEpiMonoFactorisation (r ≫ o) :=
    { I := E', e := r', m := o', fac := h.symm, e_strong_epi := strongEpi_of_epi _ }
  exact ⟨IsImage.isoExt F.toMonoIsImage G.toMonoIsImage,
    IsImage.e_isoExt_hom F.toMonoIsImage G.toMonoIsImage,
    IsImage.isoExt_hom_m F.toMonoIsImage G.toMonoIsImage⟩

end Category

variable {X : Scheme.{u}} {M N : X.Modules}

/-- To compare two module-sheaf maps, it suffices to compare their pullbacks
to one open neighbourhood of every point. -/
theorem moduleHom_eq_of_open_pullbacks {a b : M ⟶ N}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (i : Y ⟶ X) (y : Y),
      IsOpenImmersion i ∧ i y = x ∧
        (Scheme.Modules.pullback i).map a = (Scheme.Modules.pullback i).map b) :
    a = b := by
  apply Scheme.Modules.hom_ext
  intro U
  ext m
  apply TopCat.Presheaf.section_ext ⟨N.presheaf, N.isSheaf⟩ U
  intro x hx
  obtain ⟨Y, i, y, hi, rfl, he⟩ := h x
  letI := hi
  let G := Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y
  have hr := map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback i).symm he
  have hg : ((Scheme.Modules.toPresheaf X) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (i y)).map a =
      ((Scheme.Modules.toPresheaf X) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (i y)).map b :=
    map_eq_of_natIso (Scheme.Modules.restrictStalkNatIso i y) (congrArg G.map hr)
  have values := ConcreteCategory.congr_hom hg (M.presheaf.germ U (i y) hx m)
  change ((TopCat.Presheaf.stalkFunctor Ab.{u} (i y)).map a.mapPresheaf)
      (M.presheaf.germ U (i y) hx m) =
    ((TopCat.Presheaf.stalkFunctor Ab.{u} (i y)).map b.mapPresheaf)
      (M.presheaf.germ U (i y) hx m) at values
  simpa only [TopCat.Presheaf.stalkFunctor_map_germ_apply] using values

/-- A map admitting an actual retraction on a neighbourhood of each point
is a monomorphism of sheaves, even without a global retraction. -/
theorem mono_of_open_retractions {f : M ⟶ N}
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      ∃ r : N.restrict U.ι ⟶ M.restrict U.ι,
        (Scheme.Modules.restrictFunctor U.ι).map f ≫ r = 𝟙 _) : Mono f := by
  constructor
  intro P a b hab
  apply moduleHom_eq_of_open_pullbacks
  intro x
  obtain ⟨U, hx, r, hr⟩ := h x
  refine ⟨U, U.ι, ⟨x, hx⟩, inferInstance, rfl, ?_⟩
  apply map_eq_of_natIso (Scheme.Modules.restrictFunctorIsoPullback U.ι)
  let F := Scheme.Modules.restrictFunctor U.ι
  letI : Mono (F.map f) := mono_of_mono_fac hr
  apply (cancel_mono (F.map f)).1
  rw [← F.map_comp, ← F.map_comp, hab]

variable {S : Type u} {Op : S → S → Type u} {p q : S → ℕ}
variable {A B : LinearSystem X Op p q} {d : ℕ}

/-- One common public table makes the two carrier sheaves isomorphic at each sort,
identifying all the short input columns and all the short observation rows. -/
theorem carrier_iso_of_publicTable (h : publicTable A d = publicTable B d) (s : S)
    [Epi (boundedWordReachMap A s d)] [Epi (boundedWordReachMap B s d)]
    [Mono (boundedObservationMap A s d)] [Mono (boundedObservationMap B s d)] :
    ∃ e : A.carrier s ≅ B.carrier s,
      boundedWordReachMap A s d ≫ e.hom = boundedWordReachMap B s d ∧
        e.hom ≫ boundedObservationMap B s d = boundedObservationMap A s d := by
  apply compare_image_factors
  change hankelMap A s d = hankelMap B s d
  rw [← publicTable_hankelMap, ← publicTable_hankelMap, h]

/-- The empty column gives the required input equation for the comparison. -/
theorem input_comm_of_reach {s : S} {f : A.carrier s ⟶ B.carrier s}
    (h : boundedWordReachMap A s d ≫ f = boundedWordReachMap B s d) :
    A.input s ≫ f = B.input s := by
  let w : ShortInputWord Op s d := ⟨⟨s, Word.nil s⟩, Nat.zero_le _⟩
  have he := (ι_boundedWordReachMap_assoc A s d w f).symm.trans
    ((congrArg (fun k => wordColumn X p w ≫ k) h).trans (ι_boundedWordReachMap B s d w))
  simpa only [w, evaluate_nil, Category.id_comp, Category.comp_id] using he

/-- The empty row gives the required observation equation for the comparison. -/
theorem observe_comm_of_observation {s : S} {f : A.carrier s ⟶ B.carrier s}
    (h : f ≫ boundedObservationMap B s d = boundedObservationMap A s d) :
    f ≫ B.observe s = A.observe s := by
  let v : ShortOutputWord Op s d := ⟨⟨s, Word.nil s⟩, Nat.zero_le _⟩
  have he := (congrArg (fun k => f ≫ k) (boundedObservationMap_π B s d v).symm).trans
    ((Category.assoc f _ (wordRow X q v)).symm.trans
      ((congrArg (fun k => k ≫ wordRow X q v) h).trans (boundedObservationMap_π A s d v)))
  simpa only [v, evaluate_nil, Category.id_comp] using he

/-- The shifted table gives the operation equation, by cancellation against the
source epimorphism and the target monomorphism. -/
theorem operation_comm_of_publicTable (h : publicTable A d = publicTable B d)
    {s t : S} (e : Op s t) {f : A.carrier s ⟶ B.carrier s} {g : A.carrier t ⟶ B.carrier t}
    [Epi (boundedWordReachMap A s d)] [Mono (boundedObservationMap B t d)]
    (hin : boundedWordReachMap A s d ≫ f = boundedWordReachMap B s d)
    (hout : g ≫ boundedObservationMap B t d = boundedObservationMap A t d) :
    A.operation e ≫ g = f ≫ B.operation e := by
  apply (cancel_epi (boundedWordReachMap A s d)).1
  apply (cancel_mono (boundedObservationMap B t d)).1
  simp only [Category.assoc, hout]
  rw [← Category.assoc (boundedWordReachMap A s d) f, hin]
  change shiftedHankelMap A e d = shiftedHankelMap B e d
  rw [← publicTable_shiftedHankelMap, ← publicTable_shiftedHankelMap, h]

end

end SHIGURE.MinimalScheme
