import Formal.SHIGURE.Part6.ObservationSufficiency.Family.BaseChange

/-! # Unit and composition comparisons for coefficient transport

## Implementation notes

In Construction 20.5, two routes between coefficient fibers are compared
over their corresponding routes on inputs. The comparison is the unique
factor of their joint lifts, so it is natural on every solution arrow. We
allow an arbitrary specified comparison on the inputs, including a nontrivial
unitor or compositor. Equalities of iterated functors would lose precisely
these data for a pseudofunctorial input family.
-/

universe b h v u d e l n p q

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory CategoryTheory.Pseudofunctor

variable {U : Type b} [Category.{h} U] {I : Type d} [Category.{e} I]
  {J : Type l} [Category.{n} J] {L : Type p} [Category.{q} L]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u})
  [∀ a : U, IsGroupoid (F.obj ⟨a⟩)]

section Lifts

variable (i : I ⥤ U) {D : Type l} [Category.{n} D]
  {X : D ⥤ Grothendieck F} {A B : D ⥤ Grothendieck (along F i)}
  (a : X ⟶ A ⋙ includeAlong F i) (b : X ⟶ B ⋙ includeAlong F i)
  (κ : A ⋙ Grothendieck.forget (along F i) ≅ B ⋙ Grothendieck.forget (along F i))
  (w : ∀ x, (a.app x).base ≫ i.map (κ.hom.app x) = (b.app x).base)

/-- Two coefficient lifts related by a comparison of the underlying input
transports have a canonical comparison on the full categories of solutions. -/
def liftComparison : A ≅ B := by
  letI : ∀ x : I, IsGroupoid ((along F i).obj ⟨x⟩) :=
    fun x => inferInstanceAs (IsGroupoid (F.obj ⟨i.obj x⟩))
  let c (x : D) : A.obj x ⟶ B.obj x :=
    factorAlong F i (a.app x) (b.app x) (κ.hom.app x) (w x)
  letI : ∀ x, IsIso (c x).base := fun x => inferInstanceAs (IsIso (κ.hom.app x))
  letI : ∀ x, IsIso (c x) := fun x => isIso_of_base (c x)
  have hc (x : D) : a.app x ≫ (includeAlong F i).map (c x) = b.app x :=
    comp_factorAlong F i _ _ _ _
  refine NatIso.ofComponents (fun x => asIso (c x)) ?_
  intro x y f
  change A.map f ≫ c y = c x ≫ B.map f
  apply cancel_along F i (a.app x) (κ.hom.naturality f)
  have ha := a.naturality f
  have hb := b.naturality f
  dsimp only [Functor.comp_map] at ha hb
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc,
    ← ha, Category.assoc, hc, ← Category.assoc, hc, hb]

/-- The lifted comparison covers the stipulated comparison on inputs. -/
theorem liftComparison_base (x : D) :
    ((liftComparison F i a b κ w).hom.app x).base = κ.hom.app x := rfl

/-- The comparison makes the two transported diagrams coincide after
postcomposing the first lift. This equation determines it uniquely. -/
theorem liftComparison_fac (x : D) :
    a.app x ≫ (includeAlong F i).map ((liftComparison F i a b κ w).hom.app x) = b.app x :=
  comp_factorAlong F i (a.app x) (b.app x) _ (w x)

end Lifts

section Unit

variable {i : I ⥤ U} (K : I ⥤ I) (s : i ⟶ K ⋙ i) (η : K ≅ 𝟭 I)
  (e : ∀ x, s.app x ≫ i.map (η.hom.app x) = 𝟙 (i.obj x))

/-- Construction 20.5, the unit comparison of the entire coefficient
transport is induced by the corresponding comparison of the inputs. -/
def changeUnit : coefficientChange F K s ≅ 𝟭 (Grothendieck (along F i)) :=
  liftComparison F i (A := coefficientChange F K s) (B := 𝟭 _)
    (coefficientSquare F K s) (𝟙 (includeAlong F i))
    (Functor.isoWhiskerLeft (Grothendieck.forget (along F i)) η) (fun x => e x.base)

/-- The component of the unit over each input is the specified input unitor. -/
theorem changeUnit_base (x : Grothendieck (along F i)) :
    ((changeUnit F K s η e).hom.app x).base = η.hom.app x.base := rfl

/-- The coefficient lift for a unit followed by the unit comparison is
the identity in the joint category of solutions. -/
theorem changeUnit_fac (x : Grothendieck (along F i)) :
    changeLift F K s x ≫
      (includeAlong F i).map ((changeUnit F K s η e).hom.app x) = 𝟙 _ :=
  comp_factorAlong F i (changeLift F K s x) (𝟙 _) _ (e x.base)

end Unit

section Composition

variable {i : I ⥤ U} {j : J ⥤ U} {k : L ⥤ U}
  (K : I ⥤ J) (M : J ⥤ L) (N : I ⥤ L)
  (s : i ⟶ K ⋙ j) (t : j ⟶ M ⋙ k) (r : i ⟶ N ⋙ k)
  (κ : N ≅ K ⋙ M)
  (e : ∀ x, r.app x ≫ k.map (κ.hom.app x) = s.app x ≫ t.app (K.obj x))

/-- Construction 20.5, the compositor of coefficient change is the
canonical comparison of the direct and iterated lifts. -/
def changeComp : coefficientChange F N r ≅ coefficientChange F K s ⋙ coefficientChange F M t :=
  liftComparison F k (A := coefficientChange F N r)
    (B := coefficientChange F K s ⋙ coefficientChange F M t)
    (coefficientSquare F N r)
    (coefficientSquare F K s ≫ Functor.whiskerLeft _ (coefficientSquare F M t))
    (Functor.isoWhiskerLeft (Grothendieck.forget (along F i)) κ) (fun x => e x.base)

/-- The solution compositor projects to the given input compositor. -/
theorem changeComp_base (x : Grothendieck (along F i)) :
    ((changeComp F K M N s t r κ e).hom.app x).base = κ.hom.app x.base := rfl

/-- The defining triangle for two successive coefficient transports.
All three lifts and the comparison live in the same joint category. -/
theorem changeComp_fac (x : Grothendieck (along F i)) :
    changeLift F N r x ≫
      (includeAlong F k).map ((changeComp F K M N s t r κ e).hom.app x) =
    changeLift F K s x ≫ changeLift F M t ((coefficientChange F K s).obj x) :=
  comp_factorAlong F k (changeLift F N r x)
    (changeLift F K s x ≫ changeLift F M t ((coefficientChange F K s).obj x)) _ (e x.base)

end Composition

end SHIGURE.SolutionFamily
