import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Gluing

/-! # Locality of both primitive tests implies descent of the solution family

## Implementation notes

Begin before the admissibility test, with raw records, their comparison
groupoids and their restriction. Definition 10.7 is imposed separately on
these records and on the value groupoids. The input is an arbitrary point
of each fixed-rule family. On models full faithfulness suffices because
the marked global endpoint is already specified.
-/

universe u v u' v' m w m' w' b t b' t' k k'

noncomputable section

namespace SHIGURE.SolutionFamily

open CategoryTheory SHIGURE.EvaluatedDescent

variable {C : Type u} [Groupoid.{v} C] {D : Type u'} [Groupoid.{v'} D]
  {M : Type m} [Category.{w} M] {N : Type m'} [Category.{w'} N]
  {U : Type b} [Category.{t} U] [IsGroupoid U]
  {U' : Type b'} [Category.{t'} U'] [IsGroupoid U']
  {P : ObjectProperty C} {Q : ObjectProperty D} {r : C ⥤ D} (h : Local r P Q)
  {F : P.FullSubcategory ⥤ M} {G : Q.FullSubcategory ⥤ N}
  {i : U ⥤ M} {j : U' ⥤ N} {T : M ⥤ N}
  (A : Evaluation.{b,t,v,u,w,m,k} (fixed F i))
  (B : Evaluation.{b',t',v',u',w',m',k'} (fixed G j))
  {a : U} {b : U'} (e : h.allowed ⋙ G ≅ F ⋙ T) (δ : T.obj (i.obj a) ≅ j.obj b)
  (f : A.values.obj a → B.values.obj b)
  (k : Local (Discrete.functor (fun x => Discrete.mk (f x)))
    (fun x => x.as ∈ A.allowed.obj a) (fun x => x.as ∈ B.allowed.obj b))
  (z : ∀ (c : P.FullSubcategory) (α : F.obj c ≅ i.obj a),
    B.read b (h.allowed.obj c) (e.app c ≪≫ T.mapIso α ≪≫ δ) = f (A.read a c α))

/-- The restriction of admissible records is obtained from Definition 10.7.
Only the primitive evaluation equation is required of marked records. -/
def admitted : Restriction A B a b where
  records := h.allowed
  models := T
  endpoint := e
  mark := δ
  values := f
  allowed x := (k.test (Discrete.mk x)).mp
  read := z

variable [T.Full] [T.Faithful]

/-- Theorem 10.8 and §20.5 for arbitrary local semantic records. This
equivalence sends each admissible comparison to the underlying restriction. -/
def admittedGluing : A.family.obj ⟨a⟩ ≌ B.family.obj ⟨b⟩ :=
  letI : (admitted h A B e δ f k z).records.IsEquivalence := h.effective
  letI : (admitted h A B e δ f k z).models.Full := inferInstanceAs T.Full
  letI : (admitted h A B e δ f k z).models.Faithful := inferInstanceAs T.Faithful
  (admitted h A B e δ f k z).gluing k

/-- Gluing gives the equivalence of the original projection fibers of
Construction 20.5, with no extra hypothesis on their solution categories. -/
def admittedStrict : A.projection.Fiber a ≌ B.projection.Fiber b :=
  (A.strictEquivalence a).symm.trans
    ((admittedGluing h A B e δ f k z).trans (B.strictEquivalence b))

/-- A compatible local solution gives an actual total object of the global
family over the given input, together with the full local identification. -/
def assembled (y : B.family.obj ⟨b⟩) :
    Σ x : A.projection.Fiber a, (admittedStrict h A B e δ f k z).functor.obj x ≅
      (B.strictEquivalence b).functor.obj y :=
  let E := admittedStrict h A B e δ f k z
  let y' := (B.strictEquivalence b).functor.obj y
  ⟨E.inverse.obj y', E.counitIso.app y'⟩

/-- The admissibility test and the endpoint marking discard no comparison.
Each underlying comparison is exactly the restriction on the raw records. -/
theorem admitted_map {x y : A.family.obj ⟨a⟩} (g : x ⟶ y) :
    ((admittedGluing h A B e δ f k z).functor.map g).fst.fst.hom =
      r.map g.fst.fst.hom := rfl

end SHIGURE.SolutionFamily
