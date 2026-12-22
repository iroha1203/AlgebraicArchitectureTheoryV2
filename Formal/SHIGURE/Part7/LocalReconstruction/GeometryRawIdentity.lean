import Formal.SHIGURE.Part7.LocalReconstruction.GeometryChartMaps

/-! # Literal equality after raw transport (Example 22.2b)

## Implementation notes

Fix a context map and two actual presentations. In the equality mode
the raw component is equivalent to an ordinary coefficient homomorphism
satisfying the transported equality of the entire raw record. In particular
there is no independent choice of a variable or relation permutation.
This is proved in both directions, including equality on the original
coefficient graph. Transport is on the free ring before imposing relations.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

variable {L C D : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {N : C → Names L} {M : D → Names L} {R S : Type v} [CommRing R] [CommRing S]

namespace Raw

/-- Change coefficients in the two original tuples. -/
def change (p : Raw E N R) (b : R →+* S) : Raw E N S where
  relation i x := MvPolynomial.map b (p.relation i x)
  image f x := MvPolynomial.map b (p.image f x)

/-- Reindex all charts and restriction polynomials along the specified context map. -/
def reindex (q : Raw F M S) (f : OnArrows E F) : Raw E (M ∘ f.obj) S where
  relation i := q.relation (f.obj i)
  image u := q.image (f.map u)

/-- Transport of the actual presentation along literal equality of all declarations. -/
def transport {N' : C → Names L} (p : Raw E N S) (e : N = N') : Raw E N' S :=
  e ▸ p

/-- Equality of the two primitive polynomial families detects literal raw equality. -/
@[ext] theorem ext {p q : Raw E N S}
    (a : ∀ i k, p.relation i k = q.relation i k)
    (b : ∀ {i j} (u : E i j) x, p.image u x = q.image u x) : p = q := by
  have h₁ : p.relation = q.relation := funext fun i => funext (a i)
  have h₂ : @p.image = @q.image := funext fun _ => funext fun _ => funext fun u => funext (b u)
  cases p
  cases q
  cases h₁
  cases h₂
  rfl

end Raw

namespace RawMap

variable {f : OnArrows E F} {p : Raw E N R} {q : Raw F M S}

/-- A coefficient map together with the only possible links between equal declarations. -/
def fixed (f : OnArrows E F) (b : R →+* S) (e : N = M ∘ f.obj) :
    RawMap .fixed f N M R S :=
  ⟨b, fun i => ⟨⟨congrFun e i⟩⟩⟩

/-- Each fixed link contains precisely an equality of the indicated declarations. -/
theorem names_eq (a : RawMap .fixed f N M R S) : N = M ∘ f.obj :=
  funext fun i => (show ULift (PLift (N i = M (f.obj i))) from a.link i).down.down

/-- There is no additional comparison datum left after fixing the coefficient map. -/
theorem fixed_ext {a b : RawMap .fixed f N M R S} (h : a.coefficient = b.coefficient) :
    a = b := by
  have e : a.link = b.link := funext fun _ => Mode.fixed_unique _ _
  cases a
  cases b
  cases h
  cases e
  rfl

/-- The point tests are necessary and sufficient for equality after both transports. -/
theorem fixed_iff (b : R →+* S) (e : N = M ∘ f.obj) :
    (fixed f b e).Preserves p q ↔ (p.change b).transport e = q.reindex f := by
  subst N
  change (fixed f b rfl).Preserves p q ↔ p.change b = q.reindex f
  constructor
  · intro h
    exact Raw.ext h.relations h.images
  · intro h
    exact ⟨fun _ _ => rfl, fun i k => congrArg (fun t => t.relation i k) h,
      fun u x => congrArg (fun t => t.image u x) h⟩

/-- The literal equality convention, with only an existence test for the transport proof. -/
def Fixed (f : OnArrows E F) (p : Raw E N R) (q : Raw F M S) (b : R →+* S) : Prop :=
  ∃ e : N = M ∘ f.obj, (p.change b).transport e = q.reindex f

/-- Fixed raw comparisons are exactly the coefficient homomorphisms satisfying that equality. -/
def fixedEquiv (f : OnArrows E F) (p : Raw E N R) (q : Raw F M S) :
    {a : RawMap .fixed f N M R S // a.Preserves p q} ≃
      {b : R →+* S // Fixed f p q b} where
  toFun a := by
    refine ⟨a.val.coefficient, a.val.names_eq, (fixed_iff _ _).mp ?_⟩
    rw [show fixed f a.val.coefficient a.val.names_eq = a.val from fixed_ext rfl]
    exact a.property
  invFun b := ⟨fixed f b.val (Classical.choose b.property),
    (fixed_iff _ _).mpr (Classical.choose_spec b.property)⟩
  left_inv _ := Subtype.ext (fixed_ext rfl)
  right_inv _ := Subtype.ext rfl

/-- The same statement directly on the finite graph rows of the fixed convention. -/
def fixedRows (f : OnArrows E F) (p : Raw E N R) (q : Raw F M S) :
    ((rows .fixed f N M R S).check (fun a => a.Preserves p q)).Data ≃
      {b : R →+* S // Fixed f p q b} :=
  (Rows.assemble _).trans (fixedEquiv f p q)

/-- Every coefficient slot, including every negative answer, is preserved literally. -/
theorem fixed_slot (f : OnArrows E F) (p : Raw E N R) (q : Raw F M S)
    (a : ((rows .fixed f N M R S).check (fun a => a.Preserves p q)).Data) (x : R) (y : S) :
    MapTable.graph a.val.1.val () x y ↔ (fixedRows f p q a).val x = y :=
  FunctionGraph.mem_iff _ _ _

end RawMap

end SHIGURE.Reconstruction.Geometry
