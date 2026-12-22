import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawIdentity

/-! # Raw comparisons indexed by target contexts (Example 22.2b)

## Implementation notes

A map of contexts from the target to the source selects the source chart
for each target chart. Reindexing the source presentation first keeps every
target arrow in the restriction tests. Indexing the tests by source objects
would require extra choices of target objects and could omit some of them.

The abbreviation uses the existing raw graph rows over the identity of the
target. This retains the coefficient homomorphism and the links of the chosen
mode. To compose, reindex the first comparison along the second context map.
The quotient maps then come from the same tests on free polynomials, with no
choice of representatives or inverse coefficient homomorphism.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

variable {m : Mode} {L C D H J : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {I : J → J → Type u}
  {N : C → Names L} {M : D → Names L} {K : H → Names L} {P : J → Names L}
  {R S T U : Type v} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace RawMap

variable {N' : C → Names L}

/-- Reindex a comparison over one context graph on both sides, retaining
the coefficient map and selecting its link at each new object. -/
@[simps] def reindex (a : RawMap m (OnArrows.identity E) N N' R S) (g : OnArrows F E) :
    RawMap m (OnArrows.identity F) (N ∘ g.obj) (N' ∘ g.obj) R S :=
  ⟨a.coefficient, fun i => a.link (g.obj i)⟩

/-- Each raw test after reindexing uses the corresponding original object
or arrow. No injectivity or surjectivity of the context map is needed. -/
theorem Preserves.reindex {a : RawMap m (OnArrows.identity E) N N' R S}
    {p : Raw E N R} {q : Raw E N' S} (ha : a.Preserves p q) (g : OnArrows F E) :
    (a.reindex g).Preserves (p.reindex g) (q.reindex g) :=
  ⟨fun i x => ha.labels (g.obj i) x, fun i k => ha.relations (g.obj i) k,
    fun u x => ha.images (g.map u) x⟩

end RawMap

/-- The raw component of Example 22.2b at every target context, with
the source declarations selected by the given reverse context map. -/
abbrev ReturnChart (m : Mode) (g : OnArrows F E) (N : C → Names L) (M : D → Names L)
    (R S : Type v) [CommRing R] [CommRing S] :=
  RawMap m (OnArrows.identity F) (N ∘ g.obj) M R S

namespace ReturnChart

variable {g : OnArrows F E} {h : OnArrows G F} {k : OnArrows I G}
  {p : Raw E N R} {q : Raw F M S} {r : Raw G K T}

/-- Reverse context maps compose in the order that selects first the
intermediate chart and then the original chart for each final object. -/
def comp (a : ReturnChart m g N M R S) (b : ReturnChart m h M K S T) :
    ReturnChart m (h.comp g) N K R T :=
  RawMap.comp (a.reindex h) b

/-- The coefficient component of a composite is the directed composite
of the two ring homomorphisms in Example 22.2b. -/
theorem comp_coefficient (a : ReturnChart m g N M R S) (b : ReturnChart m h M K S T) :
    (comp a b).coefficient = b.coefficient.comp a.coefficient := rfl

/-- Compute a composite link at the actual intermediate context. -/
theorem comp_link (a : ReturnChart m g N M R S) (b : ReturnChart m h M K S T) (i : H) :
    (comp a b).link i = m.comp (a.link (h.obj i)) (b.link i) := rfl

/-- The induced bijections compose on variables, dependent local data
and relation indices, including the canonical transports in fixed mode. -/
theorem atChart_comp (a : ReturnChart m g N M R S) (b : ReturnChart m h M K S T) (i : H) :
    (comp a b).atChart i = (a.atChart (h.obj i)).comp (b.atChart i) :=
  m.rename_comp _ _

/-- Left unit for the comparison indexed by target charts. -/
theorem id_comp (a : ReturnChart m g N M R S) :
    comp (g := OnArrows.identity E) (RawMap.identity m E N R) a = a := by
  cases m <;> rfl

/-- Right unit for the comparison indexed by target charts. -/
theorem comp_id (a : ReturnChart m g N M R S) :
    comp (h := OnArrows.identity F) a (RawMap.identity m F M S) = a := by
  cases m <;> rfl

/-- Associativity retains the same two intermediate objects and all
dependent links in either comparison mode. -/
theorem assoc (a : ReturnChart m g N M R S) (b : ReturnChart m h M K S T)
    (c : ReturnChart m k K P T U) : comp (comp a b) c = comp a (comp b c) := by
  cases m <;> rfl

/-- In fixed mode the raw tests are equivalent to equality of the entire
target presentation after context and coefficient transport, before quotienting. -/
theorem fixed_iff (a : ReturnChart .fixed g N M R S) :
    a.Preserves (p.reindex g) q ↔ ((p.reindex g).change a.coefficient).transport a.names_eq = q := by
  have e : RawMap.fixed (OnArrows.identity F) a.coefficient a.names_eq = a :=
    RawMap.fixed_ext rfl
  have test := RawMap.fixed_iff (f := OnArrows.identity F) (p := p.reindex g) (q := q)
    a.coefficient a.names_eq
  rw [e] at test
  exact test

/-- In explicit mode the forward values at every target chart determine
the full comparison, including all inverse functions. The local data take
values in the same fiber once the variable images have been identified. -/
theorem explicit_ext {a b : ReturnChart .explicit g N M R S}
    (hc : ∀ x, a.coefficient x = b.coefficient x)
    (hv : ∀ i x, (a.atChart i).variableMap x = (b.atChart i).variableMap x)
    (hd : ∀ i x y, HEq ((a.atChart i).data x y) ((b.atChart i).data x y))
    (hr : ∀ i x, (a.atChart i).relation x = (b.atChart i).relation x) : a = b := by
  have links : a.link = b.link := by
    funext i
    change a.atChart i = b.atChart i
    have ev := Equiv.ext (hv i)
    have er := Equiv.ext (hr i)
    have ed := hd i
    generalize a.atChart i = f, b.atChart i = f' at ev er ed ⊢
    rcases f with ⟨v, d, r⟩
    rcases f' with ⟨v', d', r'⟩
    cases ev
    cases er
    have e : d = d' := funext fun x => Equiv.ext fun y => eq_of_heq (ed x y)
    cases e
    rfl
  exact congrArg₂ RawMap.mk (RingHom.ext hc) links

variable {a : ReturnChart m g N M R S} {b : ReturnChart m h M K S T}

/-- Reindexing the first tests along the second context map proves all
label, generator and restriction tests for the composite. -/
theorem preserves_comp (ha : a.Preserves (p.reindex g) q) (hb : b.Preserves (q.reindex h) r) :
    (comp a b).Preserves (p.reindex (h.comp g)) r :=
  (ha.reindex h).comp hb

/-- Compute the image of a class in the original chart at the selected
source object directly from its polynomial representative. -/
theorem quotient_project (ha : a.Preserves (p.reindex g) q) (i : D)
    (x : MvPolynomial (N (g.obj i)).Coord R) :
    ha.quotient i (Chart.project (p.relation (g.obj i)) x) =
      Chart.project (q.relation i) (a.polynomial i x) :=
  ha.quotient_project i x

/-- On every final chart the two descended maps compose through exactly
the chart selected by the second reverse context map. -/
theorem quotient_comp (ha : a.Preserves (p.reindex g) q) (hb : b.Preserves (q.reindex h) r)
    (i : H) :
    (preserves_comp ha hb).quotient i = (hb.quotient i).comp (ha.quotient (h.obj i)) :=
  (ha.reindex h).quotient_comp hb i

/-- Each target restriction commutes with the descended comparison and the
original restriction at its image. Validity supplies the two restriction maps. -/
theorem natural (ha : a.Preserves (p.reindex g) q) {s : Composition E} {t : Composition F}
    (hp : p.Valid s) (hq : q.Valid t) {i j : D} (u : F i j) (x : p.Sections (g.obj j)) :
    ha.quotient i (p.restrict hp (g.map u) x) = q.restrict hq u (ha.quotient j x) := by
  obtain ⟨z, rfl⟩ := Chart.onto _ x
  rw [Raw.restrict_project, quotient_project ha, quotient_project ha, Raw.restrict_project]
  exact congrArg (Chart.project (q.relation i)) (ha.substitute u z)

end ReturnChart

end SHIGURE.Reconstruction.Geometry
