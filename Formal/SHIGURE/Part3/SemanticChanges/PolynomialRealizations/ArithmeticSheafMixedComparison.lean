import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafMixed
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedComparisonDescent

/-! # Recovering comparisons between changes with arithmetic Laws

## Implementation notes

The comparison in Proposition 7.9(3) has four independently descended
endpoints. Conjugating its pullback by the recovering model isomorphisms
and rewriting the square with the two change recovery theorems gives a
comparison of the original local changes. This keeps the original theory
square and both inverse maps without choosing new comparison data.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

/-- For either endpoint in Proposition 7.9(3), recovery by the two model
isomorphisms is equivalent to the sortwise pullback equations of descent. -/
private theorem endpoint_recovery_iff {X Y : Scheme.{u}} (g : Y ⟶ X) {S T : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : T.signature.SortType → ℕ}
    {dA : SheafPolynomialDegreeBounds S.signature} {dB : SheafPolynomialDegreeBounds T.signature}
    {A : SheafPolynomialModel X S m dA} {B : SheafPolynomialModel X T n dB}
    {U : SheafPolynomialModel Y S m dA} {V : SheafPolynomialModel Y T n dB}
    {a : Interpretation S T} (e : A.pullback g ≅ U) (f : B.pullback g ≅ V)
    (D : SheafPolynomialEndpointIso a A B) (C : SheafPolynomialEndpointIso a U V) :
    SheafPolynomialEndpointIso.conjugateByModelIso e.symm f.symm (D.pullback g) = C ↔
      ∀ s, (Scheme.Modules.pullback g).mapIso (D.onSort s) =
        (SheafPolynomialEndpointIso.conjugateByModelIso e f C).onSort s := by
  constructor
  · rintro rfl s
    have eq := SheafPolynomialEndpointIso.conjugateByModelIso_symm e.symm f.symm (D.pullback g)
    exact congrFun (congrArg SheafPolynomialEndpointIso.onSort eq.symm) s
  · intro h
    have eq : D.pullback g = SheafPolynomialEndpointIso.conjugateByModelIso e f C :=
      SheafPolynomialEndpointIso.ext (funext h)
    rw [eq, SheafPolynomialEndpointIso.conjugateByModelIso_symm]

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {sigS sigT sigS' sigT' : Signature.{u}}
  [IsEmpty sigS.Rel] [IsEmpty sigS.Partial] [IsEmpty sigT.Rel] [IsEmpty sigT.Partial]
  [IsEmpty sigS'.Rel] [IsEmpty sigS'.Partial] [IsEmpty sigT'.Rel] [IsEmpty sigT'.Partial]
  {IS IT IS' IT' JS JT JS' JT' : Type u}
  (ES : IS → ActualPolynomialEquation sigS) (ET : IT → ActualPolynomialEquation sigT)
  (ES' : IS' → ActualPolynomialEquation sigS') (ET' : IT' → ActualPolynomialEquation sigT')
  (m : sigS.SortType → ℕ) (n : sigT.SortType → ℕ)
  (m' : sigS'.SortType → ℕ) (n' : sigT'.SortType → ℕ)
  (dA : SheafPolynomialDegreeBounds sigS) (dB : SheafPolynomialDegreeBounds sigT)
  (dA' : SheafPolynomialDegreeBounds sigS') (dB' : SheafPolynomialDegreeBounds sigT')
  (c : R →+* Γ(X, ⊤))
  (LS : JS → ArithmeticEquation R sigS) (LT : JT → ArithmeticEquation R sigT)
  (LS' : JS' → ArithmeticEquation R sigS') (LT' : JT' → ArithmeticEquation R sigT')
  (cover : FppfCover.{u,v} X)
  (DS : (arithmeticLocalProperty ES m dA c LS cover).FullSubcategory)
  (DT : (arithmeticLocalProperty ET n dB c LT cover).FullSubcategory)
  (DS' : (arithmeticLocalProperty ES' m' dA' c LS' cover).FullSubcategory)
  (DT' : (arithmeticLocalProperty ET' n' dB' c LT' cover).FullSubcategory)
  {a : Interpretation (equationTheory ES) (equationTheory ES')}
  {b : Interpretation (equationTheory ET) (equationTheory ET')}
  (i : Interpretation (equationTheory ES) (equationTheory ET))
  (j : Interpretation (equationTheory ES') (equationTheory ET'))
  (α : equationTheory ES ≅ equationTheory ES') (β : equationTheory ET ≅ equationTheory ET')
  (ha : Theory.ofInterpretation a = α.hom) (hb : Theory.ofInterpretation b = β.hom)
  (q : Theory.ofInterpretation i ≫ β.hom = α.hom ≫ Theory.ofInterpretation j)
  (L : ∀ r, SheafPolynomialChange i (DS.obj.obj r) (DT.obj.obj r))
  (M : ∀ r, SheafPolynomialChange j (DS'.obj.obj r) (DT'.obj.obj r))
  (compatibleL : PolynomialMixedCompatible ES ET m n dA dB cover DS.obj DT.obj i L)
  (compatibleM : PolynomialMixedCompatible ES' ET' m' n' dA' dB' cover DS'.obj DT'.obj j M)

local notation "W₀" => arithmeticMixedDescendedObject ES ET m n dA dB c LS LT
  cover DS DT i L compatibleL
local notation "W₁" => arithmeticMixedDescendedObject ES' ET' m' n' dA' dB' c LS' LT'
  cover DS' DT' j M compatibleM

/-- Restrict any comparison of the two generated changes in Proposition 7.9(3)
to a comparison on the original local models with their arithmetic Laws. -/
def arithmeticMixedLocalComparison
    (D : SheafPolynomialChangeComparison α β ha hb (W₀).2.2 (W₁).2.2 q) (r : cover.I₀) :
    SheafPolynomialChangeComparison α β ha hb (L r) (M r) q := by
  let E := SheafPolynomialChangeComparison.conjugateByModelIso
    (polynomialDescendedLocalModelIso ES m dA cover DS.obj r).symm
    (polynomialDescendedLocalModelIso ET n dB cover DT.obj r).symm
    (polynomialDescendedLocalModelIso ES' m' dA' cover DS'.obj r).symm
    (polynomialDescendedLocalModelIso ET' n' dB' cover DT'.obj r).symm (D.pullback (cover.f r))
  refine SheafPolynomialChangeComparison.ofRawSquare E.val ?_
  have h := (arithmeticMixedDescendedObject_recovers_iff ES ET m n dA dB c LS LT
    cover DS DT i L compatibleL (W₀).2.2).mpr rfl r
  have k := (arithmeticMixedDescendedObject_recovers_iff ES' ET' m' n' dA' dB' c LS' LT'
    cover DS' DT' j M compatibleM (W₁).2.2).mpr rfl r
  rw [← h, ← k]
  exact E.rawSquare

variable (C : ∀ r, SheafPolynomialChangeComparison α β ha hb (L r) (M r) q)
  (compatibleSource : PolynomialMixedCompatible ES ES' m m' dA dA' cover DS.obj DS'.obj a
    (fun r => (C r).val.1.toChange))
  (compatibleTarget : PolynomialMixedCompatible ET ET' n n' dB dB' cover DT.obj DT'.obj b
    (fun r => (C r).val.2.toChange))

/-- Proposition 7.9(3). The original descended comparison is the unique
comparison of the two changes with arithmetic Laws recovering the given
compatible family of full local comparisons, including the theory square. -/
theorem arithmeticMixedDescendedComparison_recovers_iff
    (D : SheafPolynomialChangeComparison α β ha hb (W₀).2.2 (W₁).2.2 q) :
    (∀ r, arithmeticMixedLocalComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
      c LS LT LS' LT' cover DS DT DS' DT' i j α β ha hb q L M compatibleL compatibleM D r = C r) ↔
      D = polynomialMixedDescendedComparison ES ET ES' ET' m n m' n' dA dB dA' dB'
        cover DS.obj DT.obj DS'.obj DT'.obj i j α β ha hb q L M compatibleL compatibleM C
        compatibleSource compatibleTarget := by
  have src (r : cover.I₀) := endpoint_recovery_iff (cover.f r)
    (polynomialDescendedLocalModelIso ES m dA cover DS.obj r)
    (polynomialDescendedLocalModelIso ES' m' dA' cover DS'.obj r) D.val.1 (C r).val.1
  have tgt (r : cover.I₀) := endpoint_recovery_iff (cover.f r)
    (polynomialDescendedLocalModelIso ET n dB cover DT.obj r)
    (polynomialDescendedLocalModelIso ET' n' dB' cover DT'.obj r) D.val.2 (C r).val.2
  constructor
  · intro h
    apply polynomialMixedDescendedComparison_unique ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS.obj DT.obj DS'.obj DT'.obj i j α β ha hb q L M compatibleL compatibleM C
      compatibleSource compatibleTarget D
    · intro r
      exact (src r).mp (congrArg Prod.fst (congrArg Subtype.val (h r)))
    · intro r
      exact (tgt r).mp (congrArg Prod.snd (congrArg Subtype.val (h r)))
  · rintro rfl r
    have h := polynomialMixedDescendedComparison_recovers ES ET ES' ET' m n m' n' dA dB dA' dB'
      cover DS.obj DT.obj DS'.obj DT'.obj i j α β ha hb q L M compatibleL compatibleM C
      compatibleSource compatibleTarget
    exact SheafPolynomialChangeComparison.ext
      (Prod.ext ((src r).mpr (h.1 r)) ((tgt r).mpr (h.2 r)))

end SHIGURE.PolynomialRealizations
