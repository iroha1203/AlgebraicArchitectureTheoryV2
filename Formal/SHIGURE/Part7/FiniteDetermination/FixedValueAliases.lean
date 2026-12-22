import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasRecords
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueExample

/-! # Fixed observation values under changes of carrier names (Theorem 23.2)

## Implementation notes

Chapters 7 and 22 require the action on prescribed values to be the identity.
Under the sortwise bijections of §23.1 the new code of a value can change,
so transport its name by precomposition with the inverse bijection.
The candidate and the fixed endpoint may use independent codes. To reuse the
finite test on one inventory we translate just the output into the input's
system of codes. The pointwise criterion below compares the names in the two
original inventories directly. Requiring the code itself to be unchanged
would exclude permutations even when the observation table moves with it.
-/

universe u v w t

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling

namespace Alias.Carriers

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable (e d : Carriers L) (m : ValueNames.{u,v,w,t} L)

/-- Combine the primitive sort bijections of §23.1 without changing any tag. -/
def states (i : I) : (L.input i).Tagged ≃ (e.labels.input i).Tagged :=
  Equiv.sigmaCongrRight (e.rename i).sort

/-- Reading the renamed state gives the actual supplied sort bijection. -/
theorem states_apply (i : I) (x : (L.input i).Tagged) :
    e.states i x = ⟨x.1,(e.rename i).sort x.1 x.2⟩ := rfl

/-- Transport the prescribed names at exactly the fixed sorts of Chapter 7. -/
def valueNames : ValueNames e.labels where
  Name := m.Name
  equal := m.equal
  name i x := m.name i ((e.states i).symm x)
  defined i x := by
    rw [m.defined, (e.rename i).fixed]
    rfl
  unique i x y c h k := (e.states i).symm.injective (m.unique i _ _ c h k)

/-- The name of every fixed value, and the absence of a name elsewhere,
are unchanged when the carrier and the names move together. -/
theorem value_names_apply (i : I) (x : (L.input i).Tagged) :
    (e.valueNames m).name i (e.states i x) = m.name i x :=
  congrArg (m.name i) ((e.states i).symm_apply_apply x)

/-- An independently prescribed display agrees with the transported one
exactly when it commutes with the given sortwise bijections. The equivalence
of names can be the identity when keeping the Chapter 7 labels unchanged. -/
theorem value_names_iff (n : ValueNames.{u,v,w,t} e.labels) (q : m.Name ≃ n.Name) :
    (∀ i x, n.name i x = ((e.valueNames m).name i x).map q) ↔
      ∀ i p, n.name i (e.states i p) = (m.name i p).map q := by
  constructor
  · intro h i p
    rw [h, value_names_apply]
  · intro h i x
    obtain ⟨p,rfl⟩ := (e.states i).surjective x
    rw [h, value_names_apply]

/-- The finite test between two independently renamed inventories of §23.1. -/
def testTo (i j : I) (f : (e.labels.input i).Tagged → (d.labels.input j).Tagged) : Bool :=
  (e.valueNames m).test i j (e.states j ∘ (d.states j).symm ∘ f)

/-- With a single system of codes, the original fixed-value test suffices. -/
theorem test_to_self (i j : I) (f : (e.labels.input i).Tagged → (e.labels.input j).Tagged) :
    e.testTo e m i j f = (e.valueNames m).test i j f := by
  apply congrArg ((e.valueNames m).test i j)
  exact funext fun x => (e.states j).apply_symm_apply (f x)

/-- The finite test checks the fixed names at the two actual endpoints of the map. -/
theorem test_to_iff (i j : I) (f : (e.labels.input i).Tagged → (d.labels.input j).Tagged) :
    e.testTo d m i j f = true ↔
      ∀ x c, (e.valueNames m).name i x = some c → (d.valueNames m).name j (f x) = some c := by
  rw [testTo, ValueNames.test_iff]
  refine forall_congr' fun x => forall_congr' fun c => imp_congr_right fun _ => ?_
  rw [Function.comp_apply, value_names_apply]
  rfl

/-- Any commuting pair of state tables gives the same Boolean result in both
inventories, including for arbitrary noninvertible changes in Theorem 23.2. -/
theorem test_to_eq {i j : I} (f : (L.input i).Tagged → (L.input j).Tagged)
    (g : (e.labels.input i).Tagged → (d.labels.input j).Tagged)
    (h : ∀ x, g (e.states i x) = d.states j (f x)) :
    e.testTo d m i j g = m.test i j f := by
  apply Bool.eq_iff_iff.mpr
  rw [test_to_iff, ValueNames.test_iff]
  constructor
  · intro ht x c hx
    have hc := ht (e.states i x) c ((e.value_names_apply m i x).trans hx)
    rw [h, value_names_apply] at hc
    exact hc
  · intro ht x c hx
    obtain ⟨y,rfl⟩ := (e.states i).surjective x
    rw [value_names_apply] at hx
    rw [h, value_names_apply]
    exact ht y c hx

/-- The semantic fixed-value requirement is preserved and reflected on the
raw state tables of any single renamed labeling. -/
theorem keeps_iff {i j : I} (f : (L.input i).Tagged → (L.input j).Tagged)
    (g : (e.labels.input i).Tagged → (e.labels.input j).Tagged)
    (h : ∀ x, g (e.states i x) = e.states j (f x)) :
    (e.valueNames m).Keeps i j g ↔ m.Keeps i j f := by
  rw [← ValueNames.test_iff, ← ValueNames.test_iff, ← e.test_to_self,
    e.test_to_eq e m f g h]

/-- An existing display can be used for every comparison when the names
commute with the carrier renaming. No order on the finite lists is required. -/
theorem test_eq_of_names (n : ValueNames.{u,v,w,t} e.labels) (q : m.Name ≃ n.Name)
    (hn : ∀ i p, n.name i (e.states i p) = (m.name i p).map q)
    (i j : I) (f : (e.labels.input i).Tagged → (e.labels.input j).Tagged) :
    n.test i j f = (e.valueNames m).test i j f := by
  have h := (e.value_names_iff m n q).mpr hn
  apply Bool.eq_iff_iff.mpr
  rw [ValueNames.test_iff, ValueNames.test_iff]
  constructor
  · intro ht x c hx
    have hc := ht x (q c) ((h i x).trans (by rw [hx]; rfl))
    rw [h, Option.map_eq_some_iff] at hc
    obtain ⟨a,ha,he⟩ := hc
    exact ha.trans (congrArg some (q.injective he))
  · intro ht x c hx
    rw [h, Option.map_eq_some_iff] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    rw [h,ht x a ha]
    rfl

variable {x y : L.Node}

/-- The conjugation in the actual total category acts by the specified
bijections even when the two inventories are renamed independently. -/
theorem action_hom_congr (f : x.obj ⟶ y.obj) (p : x.States) :
    Total.action ((e.iso x).homCongr (d.iso y) f) (e.states x.index p) =
      d.states y.index (Total.action f p) := by
  have h : e.states x.index p = Total.action (e.iso x).hom p :=
    (e.iso_action x p).symm
  have k : Total.action (e.iso x).inv (Total.action (e.iso x).hom p) = p :=
    (Total.equivalence (e.iso x)).left_inv p
  rw [h, Iso.homCongr_apply, Total.action_comp, Total.action_comp,
    Function.comp_apply, k, Function.comp_apply]
  exact d.iso_action y _

/-- The test is invariant on every semantic edge over its original interpretation. -/
theorem test_to_hom_congr (f : x.obj ⟶ y.obj) :
    e.testTo d m x.index y.index (Total.action ((e.iso x).homCongr (d.iso y) f)) =
      m.test x.index y.index (Total.action f) :=
  e.test_to_eq d m (Total.action f) _ (e.action_hom_congr d f)

/-- In a single renamed diagram the semantic test applies directly to the
moved arrow, with no manual conversion between its endpoints. -/
theorem test_hom_congr (f : x.obj ⟶ y.obj) :
    (e.valueNames m).test x.index y.index (Total.action ((e.iso x).homCongr (e.iso y) f)) =
      m.test x.index y.index (Total.action f) := by
  rw [← e.test_to_self]
  exact e.test_to_hom_congr e m f

/-- Transport and inverse transport identify every semantic Hom satisfying
the Chapter 7 fixed-value equations, without an invertibility assumption. -/
noncomputable def fixedHom (x y : L.Node) :
    {f : x.obj ⟶ y.obj // m.Keeps x.index y.index (Total.action f)} ≃
      {g : (e.node x).obj ⟶ (d.node y).obj //
        e.testTo d m x.index y.index (Total.action g) = true} :=
  Equiv.subtypeEquiv ((e.iso x).homCongr (d.iso y)) fun f => by
    rw [test_to_hom_congr, ValueNames.test_iff]

/-- The equivalence on fixed-value maps is the original conjugation of the
full Hom, so it retains the theory interpretation as well as the action. -/
theorem fixed_hom_val (f : {f : x.obj ⟶ y.obj // m.Keeps x.index y.index (Total.action f)}) :
    (e.fixedHom d m x y f).val = (e.iso x).homCongr (d.iso y) f.val := rfl

/-- Check both actions of an actual isomorphism of independently named
models, as required for the fixed identifications in Theorem 23.2. -/
noncomputable def checkIso (x y : L.Node) (f : (e.node x).obj ≅ (d.node y).obj) : Bool :=
  e.testTo d m x.index y.index (Total.action f.hom) &&
    d.testTo e m y.index x.index (Total.action f.inv)

/-- The two checks read the prescribed names at every fixed state of either model. -/
theorem check_iso_iff (f : (e.node x).obj ≅ (d.node y).obj) :
    e.checkIso d m x y f = true ↔
      (∀ p c, (e.valueNames m).name x.index p = some c →
        (d.valueNames m).name y.index (Total.action f.hom p) = some c) ∧
      (∀ p c, (d.valueNames m).name y.index p = some c →
        (e.valueNames m).name x.index (Total.action f.inv p) = some c) := by
  rw [checkIso, Bool.and_eq_true, test_to_iff, test_to_iff]

/-- Conjugating a candidate comparison or a fixed identification gives exactly
its original two finite tests, on the forward and inverse arrow respectively. -/
theorem check_iso_congr (f : x ⟶ y) :
    e.checkIso d m x y ((e.iso x).isoCongr (d.iso y) (Node.realize f)) = m.check f := by
  have h : ((e.iso x).isoCongr (d.iso y) (Node.realize f)).hom =
      (e.iso x).homCongr (d.iso y) (Node.realize f).hom := rfl
  have k : ((e.iso x).isoCongr (d.iso y) (Node.realize f)).inv =
      (d.iso y).homCongr (e.iso x) (Node.realize f).inv :=
    Category.assoc (d.iso y).inv (Node.realize f).inv (e.iso x).hom
  rw [checkIso, h, k, test_to_hom_congr, test_to_hom_congr]
  rfl

/-- Within one renamed diagram the check on an actual comparison agrees with
the two raw tests at the new names, including its inverse action. -/
theorem check_iso_self (f : e.node x ⟶ e.node y) :
    e.checkIso e m x y (Node.realize f) = (e.valueNames m).check f := by
  rw [checkIso, test_to_self, test_to_self]
  rfl

end Alias.Carriers

namespace ValueNames

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}

/-- Keeping one and the same display of fixed labels forces precisely the
identity on the fixed sorts. Ordinary sorts may still be permuted. -/
theorem same_display_iff (m : ValueNames L) (i : I)
    (p : ∀ s, Equiv.Perm ((L.input i).frame.carrier s)) :
    (∀ x, m.name i ⟨x.1,p x.1 x.2⟩ = m.name i x) ↔
      ∀ s ∈ (L.input i).frame.fixed, ∀ z, p s z = z := by
  constructor
  · intro h s hs z
    have hk : m.Keeps i i (fun x => ⟨x.1,p x.1 x.2⟩) :=
      fun x _ hx => (h x).trans hx
    exact eq_of_heq (Sigma.mk.inj (m.fixes hk ⟨s,z⟩ hs)).2
  · rintro h ⟨s,z⟩
    by_cases hs : s ∈ (L.input i).frame.fixed
    · exact congrArg (fun y => m.name i ⟨s,y⟩) (h s hs z)
    · have k (a) : m.name i ⟨s,a⟩ = none := by
        apply Option.eq_none_iff_forall_not_mem.mpr
        intro c hc
        exact hs ((m.defined i ⟨s,a⟩).mp (Option.isSome_iff_exists.mpr ⟨c,hc⟩))
      exact (k _).trans (k _).symm

end ValueNames

namespace FixedValueExample

/-- Swap the codes of the two observed Boolean states, keeping the same
signature and the same single slot in the choice example of Theorem 22.2. -/
def swapped : Alias.Carriers labels :=
  ⟨labels.input,fun _ => ⟨fun _ => ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,
    rfl,Equiv.refl _⟩⟩

/-- The same exchange of observed states passes as a change of coordinates
to a renamed inventory and fails as a comparison in the unchanged display. -/
theorem moved_value :
    let unchanged : Alias.Carriers labels :=
      ⟨labels.input,fun _ => ⟨fun _ => Equiv.refl _,rfl,Equiv.refl _⟩⟩
    (swapped.valueNames fixed).name ⟨()⟩ ⟨(),true⟩ = some false ∧
    unchanged.testTo swapped fixed ⟨()⟩ ⟨()⟩ (Node.forward exchange) = true ∧
    unchanged.testTo swapped fixed ⟨()⟩ ⟨()⟩ id = false ∧
    (swapped.valueNames fixed).test ⟨()⟩ ⟨()⟩ id = true ∧
    (swapped.valueNames fixed).test ⟨()⟩ ⟨()⟩ (Node.forward exchange) = false ∧
    fixed.test ⟨()⟩ ⟨()⟩ (swapped.states ⟨()⟩) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end FixedValueExample

end SHIGURE.FiniteDetermination.Search
