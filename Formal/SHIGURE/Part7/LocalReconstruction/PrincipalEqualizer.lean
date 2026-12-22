import Formal.SHIGURE.Part7.LocalReconstruction.PrincipalTestCover
import Formal.SHIGURE.Part7.LocalReconstruction.SheafCarriers
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPredicates

/-! # Equalizers on the finite principal covers (Theorem 22.2a)

## Implementation notes

The first and second restrictions below are maps from the sections on
the two localizations to the sections on the localization at the product.
Their equality detects all common refinements. This gives the ordinary
equalizer form of the sheaf condition using just finite principal families.
We also reduce locality of a relation or domain entry to these families.
-/

namespace SHIGURE.Reconstruction.AffineTests

open CategoryTheory Opposite SheafTables

universe u v

noncomputable section

variable {R : CommRingCat.{u}} {A B : Site R}

/-- Any restriction through a given localization lands in its principal open. -/
theorem range_comp (a : ring A) (g : B ⟶ away A a) :
    Set.range ((spectrum R).map (g ≫ basic A a)).left ⊆
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum (ring A))) := by
  rw [← basic_range, Functor.map_comp]
  rintro _ ⟨p, rfl⟩
  exact ⟨((spectrum R).map g).left p, rfl⟩

/-- Every common refinement of two basic opens factors through localization at
the product. Uniqueness follows from the monomorphisms to the test. -/
theorem refine_overlap (a b : ring A) (f : B ⟶ away A a) (g : B ⟶ away A b)
    (h : f ≫ basic A a = g ≫ basic A b) :
    ∃ k : B ⟶ away A (a * b), k ≫ fst A a b = f ∧ k ≫ snd A a b = g := by
  have hh : Set.range ((spectrum R).map (f ≫ basic A a)).left ⊆
      (PrimeSpectrum.basicOpen (a * b) : Set (PrimeSpectrum (ring A))) := by
    rw [PrimeSpectrum.basicOpen_mul]
    have hb := range_comp b g
    rw [← h] at hb
    exact fun _ hp => ⟨range_comp a f hp, hb hp⟩
  obtain ⟨k, hk⟩ := factor A _ _ hh
  refine ⟨k, (cancel_mono (basic A a)).mp ?_, (cancel_mono (basic A b)).mp ?_⟩
  · rw [Category.assoc, fst_basic, hk]
  · rw [Category.assoc, snd_basic, hk, h]

variable (P : (Site R)ᵒᵖ ⥤ Type v) (A : Site R) (s : Finset (ring A))

/-- Overlap equations for a family of sections on the localizations. -/
def Agrees (x : ∀ i : s, P.obj (op (away A i.val))) : Prop :=
  ∀ i j : s, P.map (fst A i.val j.val).op (x i) = P.map (snd A i.val j.val).op (x j)

/-- Pairwise agreement in the product localization is equivalent to agreement
after transport to every common test algebra. -/
theorem agrees_iff (x : ∀ i : s, P.obj (op (away A i.val))) :
    Agrees P A s x ↔ Presieve.Arrows.Compatible P (fun i : s => basic A i.val) x := by
  constructor
  · intro ha i j D f g h
    obtain ⟨k, rfl, rfl⟩ := refine_overlap i.val j.val f g h
    rw [op_comp, op_comp, FunctorToTypes.map_comp_apply, FunctorToTypes.map_comp_apply, ha i j]
  · intro ha i j
    exact ha i j _ _ _ ((fst_basic A i.val j.val).trans (snd_basic A i.val j.val).symm)

/-- The canonical map to the product is a bijection onto the equalizer of the
two restrictions, in existence and uniqueness form. -/
def Equalizer : Prop :=
  ∀ x : ∀ i : s, P.obj (op (away A i.val)), Agrees P A s x →
    ∃! t : P.obj (op A), ∀ i : s, P.map (basic A i.val).op t = x i

/-- The displayed equalizer is the sheaf condition for this family of arrows. -/
theorem equalizer_iff : Equalizer P A s ↔ Presieve.IsSheafFor P (family A s) := by
  rw [Equalizer, family_eq_ofArrows, Presieve.isSheafFor_arrows_iff]
  exact forall_congr' fun x => imp_congr (agrees_iff P A s x) Iff.rfl

/-- Exactly the finite principal-cover tests on a carrier with its transport maps. -/
def PrincipalMatching : Prop :=
  ∀ (B : Site R) (t : Finset (ring B)), Ideal.span (t : Set (ring B)) = ⊤ → Equalizer P B t

/-- A finite principal subcover suffices to distinguish any two given sections. -/
theorem separated (h : PrincipalMatching P) (S : Sieve A) (hs : S ∈ topology R A) :
    Presieve.IsSeparatedFor P S.arrows := by
  obtain ⟨t, ht, sub⟩ := exists_subcover A S hs
  have he := ((equalizer_iff P _ _).mp (h A t ht)).isSeparatedFor
  intro x y z hy hz
  apply he.ext
  intro B g hg
  have hm := sub g (Sieve.le_generate _ _ hg)
  exact (hy g hm).trans (hz g hm).symm

/-- Theorem 22.2a. The finite principal equalizers suffice on the whole affine
site. Restricting an arbitrary sheaf to those tests gives the converse. -/
theorem principal_iff : PrincipalMatching P ↔ Presheaf.IsSheaf (topology R) P := by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · intro h B S hs
    obtain ⟨t, ht, sub⟩ := exists_subcover B S hs
    have he := (equalizer_iff P _ _).mp (h B t ht)
    rw [Presieve.isSheafFor_iff_generate] at he
    refine Presieve.isSheafFor_subsieve_aux P sub he ?_
    intro D g _
    exact separated P D h _ ((topology R).pullback_stable g (family_cover B t ht))
  · intro h B t ht
    apply (equalizer_iff P _ _).mpr
    rw [Presieve.isSheafFor_iff_generate]
    exact h _ (family_cover B t ht)

/-- The carrier condition used in the general table assembly can therefore
be checked exclusively by localizations and their double restrictions. -/
theorem matching_principal_iff :
    Matching (topology R) P ↔ PrincipalMatching P :=
  (matching_iff _ _).trans (principal_iff _).symm

variable {F : Sheaf (topology R) (Type v)}

/-- Finite membership tables with forward transport and descent on the given
localizations. The antecedent on an empty family is vacuous. -/
def PrincipalMembership (d : MembershipTable F) : Prop :=
  (∀ ⦃U V : (Site R)ᵒᵖ⦄ (f : U ⟶ V) (x : F.val.obj U),
    accepts d U x → accepts d V (F.val.map f x)) ∧
  (∀ (B : Site R) (t : Finset (ring B)), Ideal.span (t : Set (ring B)) = ⊤ →
    ∀ x : F.val.obj (op B),
      (∀ i : t, accepts d _ (F.val.map (basic B i.val).op x)) → accepts d (op B) x)

/-- Theorem 22.2a for membership. Finite principal tests give exactly
locality on the affine site, for relations and partial domains alike. -/
theorem principalMembership_iff (d : MembershipTable F) :
    PrincipalMembership (F := F) d ↔ LocalMembership (F := F) d := by
  constructor
  · rintro ⟨hf, hl⟩
    refine ⟨hf, ?_⟩
    intro U x S hs h
    obtain ⟨t, ht, sub⟩ := (principal_basis U.unop S).mp hs
    exact hl _ t ht x fun i => h _ (sub i)
  · rintro ⟨hf, hl⟩
    refine ⟨hf, ?_⟩
    intro B t ht x h
    apply hl (op B) x _ (family_cover B t ht)
    rintro D g ⟨V, f, j, hj, rfl⟩
    rcases hj with ⟨i⟩
    rw [op_comp, FunctorToTypes.map_comp_apply]
    exact hf f.op _ (h i)

end

end SHIGURE.Reconstruction.AffineTests
