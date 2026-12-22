import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRawMaps

/-! # Coefficient and variable transport on chart rings (Example 22.2b)

## Implementation notes

The same substitution on the free ring handles coefficients, evaluation,
relation indices and variable images under restriction. All comparison
tests are on raw polynomials. The quotient homomorphism and its naturality
are consequences. The argument also works when the coefficient map has
a nonzero kernel.
-/

noncomputable section

universe u v w x

namespace SHIGURE.Reconstruction.Geometry.RawMap

variable {m : Mode} {L C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u} {f : OnArrows E F} {g : OnArrows F G}
  {N : C → Names L} {M : D → Names L} {K : H → Names L}
  {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]

/-- The raw substitution on each actual chart. -/
def polynomial (a : RawMap m f N M R S) (i : C) :
    MvPolynomial (N i).Coord R →+* MvPolynomial (M (f.obj i)).Coord S :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp a.coefficient)
    (fun x => MvPolynomial.X ((a.atChart i).variableMap x))

/-- Simplify transport of a coefficient to the directed coefficient comparison. -/
@[simp] theorem coefficient_apply (a : RawMap m f N M R S) (i : C) (r : R) :
    a.polynomial i (MvPolynomial.C r) = MvPolynomial.C (a.coefficient r) :=
  MvPolynomial.eval₂Hom_C _ _ _

/-- Simplify transport of a variable to the chosen or canonical renaming. -/
@[simp] theorem variable_apply (a : RawMap m f N M R S) (i : C) (x : (N i).Coord) :
    a.polynomial i (MvPolynomial.X x) = MvPolynomial.X ((a.atChart i).variableMap x) :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- The coefficient and variable squares give the evaluation square for every test. -/
theorem evaluation (a : RawMap m f N M R S) (i : C)
    {U : Type w} [CommRing U] {V : Type x} [CommRing V] (c : R →+* U) (d : S →+* V)
    (φ : U →+* V) (x : (N i).Coord → U) (y : (M (f.obj i)).Coord → V)
    (hc : ∀ r, φ (c r) = d (a.coefficient r))
    (hx : ∀ j, φ (x j) = y ((a.atChart i).variableMap j)) (p : MvPolynomial (N i).Coord R) :
    φ (MvPolynomial.eval₂Hom c x p) = MvPolynomial.eval₂Hom d y (a.polynomial i p) := by
  have h : φ.comp (MvPolynomial.eval₂Hom c x) =
      (MvPolynomial.eval₂Hom d y).comp (a.polynomial i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, coefficient_apply, MvPolynomial.eval₂Hom_C, hc]
    · intro j
      simp only [RingHom.comp_apply, variable_apply, MvPolynomial.eval₂Hom_X', hx]
  exact RingHom.congr_fun h p

/-- Identity substitution fixes every polynomial. -/
theorem polynomial_id (m : Mode) (E : C → C → Type u) (i : C)
    (p : MvPolynomial (N i).Coord R) :
    (identity m E N R).polynomial i p = p := by
  have h : (identity m E N R).polynomial i = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [coefficient_apply]
      rfl
    · intro z
      rw [variable_apply]
      change MvPolynomial.X ((m.rename (m.identity (N i))).variableMap z) = MvPolynomial.X z
      rw [Mode.rename_identity]
      rfl
  exact RingHom.congr_fun h p

/-- Polynomial transport commutes with the two raw compositions. -/
theorem polynomial_comp (a : RawMap m f N M R S) (b : RawMap m g M K S T)
    (i : C) (p : MvPolynomial (N i).Coord R) :
    (a.comp b).polynomial i p = b.polynomial (f.obj i) (a.polynomial i p) := by
  have h : (a.comp b).polynomial i = (b.polynomial (f.obj i)).comp (a.polynomial i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change _ = b.polynomial (f.obj i) (a.polynomial i (MvPolynomial.C r))
      rw [coefficient_apply, coefficient_apply, coefficient_apply]
      rfl
    · intro z
      change _ = b.polynomial (f.obj i) (a.polynomial i (MvPolynomial.X z))
      rw [variable_apply, variable_apply, variable_apply, atChart_comp]
      rfl
  exact RingHom.congr_fun h p

/-- The independent tests on the two raw tuples and the matching declarations. -/
structure Preserves (a : RawMap m f N M R S) (p : Raw E N R) (q : Raw F M S) : Prop where
  /-- Labels agree at the corresponding coordinates. -/
  labels : ∀ i x, (M (f.obj i)).label ((a.atChart i).variableMap x) = (N i).label x
  /-- A specified generator goes to that very generator, before quotienting. -/
  relations : ∀ i k, a.polynomial i (p.relation i k) =
    q.relation (f.obj i) ((a.atChart i).relation k)
  /-- Each variable image under a restriction satisfies the raw polynomial square. -/
  images : ∀ {i j} (u : E i j) x, a.polynomial i (p.image u x) =
    q.image (f.map u) ((a.atChart j).variableMap x)

variable {a : RawMap m f N M R S} {b : RawMap m g M K S T}
  {p : Raw E N R} {q : Raw F M S} {r : Raw G K T}

/-- Identity satisfies the label and both polynomial tests. -/
theorem preserves_id (m : Mode) (p : Raw E N R) :
    (identity m E N R).Preserves p p := by
  have h (i : C) : (identity m E N R).atChart i = Renaming.identity (N i) :=
    m.rename_identity _
  constructor
  · intro i x
    rw [h]
    rfl
  · intro i k
    rw [polynomial_id, h]
    rfl
  · intro i j u x
    rw [polynomial_id, h]
    rfl

/-- The same substitution proves preservation for both raw conventions. -/
theorem Preserves.comp (h : a.Preserves p q) (k : b.Preserves q r) :
    (a.comp b).Preserves p r := by
  constructor
  · intro i x
    rw [atChart_comp]
    exact (k.labels _ _).trans (h.labels i x)
  · intro i z
    rw [polynomial_comp, h.relations, k.relations, atChart_comp]
    rfl
  · intro i j u x
    rw [polynomial_comp, h.images, k.images, atChart_comp]
    rfl

namespace Preserves

variable (h : a.Preserves p q)

include h in

/-- The tested variable images imply the restriction square for the entire free algebra. -/
theorem substitute {i j} (u : E i j) (x : MvPolynomial (N j).Coord R) :
    a.polynomial i (p.substitute u x) = q.substitute (f.map u) (a.polynomial j x) := by
  have e : (a.polynomial i).comp (p.substitute u) =
      (q.substitute (f.map u)).comp (a.polynomial j) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      simp only [RingHom.comp_apply, Raw.substitute_C, coefficient_apply]
    · intro y
      simp only [RingHom.comp_apply, Raw.substitute_X, variable_apply, h.images]
  exact RingHom.congr_fun e x

/-- The recovered comparison of chart rings, obtained by descent of the tested polynomials. -/
def quotient (h : a.Preserves p q) (i : C) : p.Sections i →+* q.Sections (f.obj i) :=
  Chart.descend (p.relation i)
    ((Chart.project (q.relation (f.obj i))).comp (a.polynomial i))
    (fun k => by rw [RingHom.comp_apply, h.relations, Chart.vanish])

/-- Simplify a projected class under comparison to the polynomial image followed by projection. -/
@[simp] theorem quotient_project (i : C) (x : MvPolynomial (N i).Coord R) :
    h.quotient i (Chart.project (p.relation i) x) =
      Chart.project (q.relation (f.obj i)) (a.polynomial i x) := rfl

/-- The ring maps commute with every actual chart restriction. -/
theorem natural {s : Composition E} {t : Composition F}
    (hp : p.Valid s) (hq : q.Valid t) {i j} (u : E i j) (x : p.Sections j) :
    h.quotient i (p.restrict hp u x) = q.restrict hq (f.map u) (h.quotient j x) := by
  obtain ⟨z, rfl⟩ := Chart.onto _ x
  rw [Raw.restrict_project, quotient_project, h.substitute, quotient_project, Raw.restrict_project]

/-- Composition on all the recovered chart rings is ordinary ring homomorphism composition. -/
theorem quotient_comp (k : b.Preserves q r) (i : C) :
    (h.comp k).quotient i = (k.quotient (f.obj i)).comp (h.quotient i) := by
  apply Chart.hom_ext
  intro x
  exact congrArg (Chart.project (r.relation (g.obj (f.obj i)))) (polynomial_comp a b i x)

end Preserves

/-- The identity comparison induces the actual identity ring homomorphism. -/
theorem quotient_id (m : Mode) (p : Raw E N R) (i : C) :
    (preserves_id m p).quotient i = RingHom.id _ := by
  apply Chart.hom_ext
  intro x
  rw [Preserves.quotient_project, polynomial_id]
  rfl

end SHIGURE.Reconstruction.Geometry.RawMap
