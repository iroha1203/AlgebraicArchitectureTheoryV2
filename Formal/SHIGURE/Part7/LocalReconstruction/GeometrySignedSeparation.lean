import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedPoints

/-! # Separation by signed point queries in Example 22.2b

## Implementation notes

The forward and return context maps are independent. Recover both on objects
and arrows before comparing the realization and chart entries over them.
On each target chart, inverting the map on the total space of local data
recovers the forward values with their variable tags. The variable query
itself is still needed when a variable has no local values.
-/

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedMap

variable {L : Type u} {m : Mode} {glue : Bool}
  {X Y : Refined.{u,v} m glue L} {a b : SignedMap X Y}

/-- The same endpoint test determines the operation map and both context
maps in Example 22.2b, even if several objects have the same image. -/
private theorem arrows_eq {C D : Type u} {E : C → C → Type u} {F : D → D → Type u}
    {f g : OnArrows E F} (ho : ∀ i, f.obj i = g.obj i)
    (hm : ∀ i j (x : E i j), HEq (f.map x) (g.map x)) : f = g := by
  rcases f with ⟨p, q⟩
  rcases g with ⟨p', q'⟩
  have e : p = p' := funext ho
  subst p'
  have eq : @q = @q' := by
    funext i j x
    exact eq_of_heq (hm i j x)
  cases eq
  rfl

/-- The first two layers of a signed comparison use a bijection only on Atoms. -/
private theorem base_eq (h : ∀ x, a.forward x = b.forward x) : a.base = b.base := by
  have hs : a.base.source = b.base.source := funext fun x => Forward.source.inj (h (.source x))
  have ha : a.base.atom = b.base.atom := Equiv.ext fun x => Forward.atom.inj (h (.atom x))
  have ho : a.base.objects = b.base.objects := arrows_eq
    (fun i => Forward.object.inj (h (.object i)))
    (fun i j x => (Forward.operation.inj (h (.operation i j x))).2.2)
  change BaseMap.mk a.base.source a.base.atom a.base.objects = b.base
  rw [hs, ha, ho]

/-- In the law layer the index and axis queries identify the fibers of all
four evaluation maps and of the signature coordinate bijections. -/
private theorem law_eq (h : ∀ x, a.forward x = b.forward x) : a.law = b.law := by
  have hi : a.law.index = b.law.index := Equiv.ext fun i => Forward.law.inj (h (.law i))
  have ha : a.law.axis = b.law.axis := funext fun i => Forward.signature.inj (h (.signature i))
  have hq : a.law.quantity = b.law.quantity :=
    funext fun i => Forward.quantity.inj (h (.quantity i))
  have hp : a.law.predicate = b.law.predicate :=
    funext fun i => Forward.predicate.inj (h (.predicate i))
  have hu : ∀ i x, HEq (a.law.input i x) (b.law.input i x) :=
    fun i x => (Forward.input.inj (h (.input i x))).2
  have ht : ∀ i x, HEq (a.law.term i x) (b.law.term i x) :=
    fun i x => (Forward.term.inj (h (.term i x))).2
  have hv : ∀ i x, HEq (a.law.result i x) (b.law.result i x) :=
    fun i x => (Forward.result.inj (h (.result i x))).2
  have hd : ∀ i x, HEq (a.law.detector i x) (b.law.detector i x) :=
    fun i x => (Forward.detector.inj (h (.detector i x))).2
  have hc : ∀ i x, HEq (a.law.coordinate i x) (b.law.coordinate i x) :=
    fun i x => (Forward.coordinate.inj (h (.coordinate i x))).2
  generalize a.law = f, b.law = g at hi ha hq hp hu ht hv hd hc ⊢
  rcases f with ⟨i, u, t, v, d, q, p, j, c⟩
  rcases g with ⟨i', u', t', v', d', q', p', j', c'⟩
  cases hi
  cases ha
  cases hq
  cases hp
  have eu : u = u' := funext fun k => funext fun x => eq_of_heq (hu k x)
  have et : t = t' := funext fun k => funext fun x => eq_of_heq (ht k x)
  have ev : v = v' := funext fun k => funext fun x => eq_of_heq (hv k x)
  have ed : d = d' := funext fun k => funext fun x => eq_of_heq (hd k x)
  have ec : c = c' := funext fun k => Equiv.ext fun x => eq_of_heq (hc k x)
  subst u' t' v' d' c'
  rfl

/-- Forward context queries determine each observable isomorphism over the
recovered context graph independently of the return map. -/
private theorem context_eq (h : ∀ x, a.forward x = b.forward x) :
    a.context = b.context := by
  have he : a.context.arrows = b.context.arrows := arrows_eq
    (fun i => Forward.context.inj (h (.context i)))
    (fun i j x => (Forward.arrow.inj (h (.arrow i j x))).2.2)
  have hr : ∀ i x, HEq (a.context.observable i x) (b.context.observable i x) :=
    fun i x => (Forward.observable.inj (h (.observable i x))).2
  generalize a.context = f, b.context = g at he hr ⊢
  rcases f with ⟨p, r⟩
  rcases g with ⟨p', r'⟩
  cases he
  have er : r = r' := by
    funext i
    letI := X.basic.data.context.ring i
    letI := Y.basic.data.context.ring (p.obj i)
    exact RingEquiv.ext fun x => eq_of_heq (hr i x)
  cases er
  rfl

/-- For a fixed return graph the coefficient query goes forward. All chart
queries go backward, including the local datum paired with its variable. -/
private theorem raw_eq {C D : Type u} {E : C → C → Type u} {F : D → D → Type u}
    {N : C → Names L} {M : D → Names L} {R S : Type v} [CommRing R] [CommRing S]
    {g : OnArrows F E} {f k : ReturnChart m g N M R S}
    (he : ∀ x, f.coefficient x = k.coefficient x)
    (hv : ∀ i x, (f.atChart i).variableMap.symm x = (k.atChart i).variableMap.symm x)
    (hd : ∀ i z, (f.atChart i).total.symm z = (k.atChart i).total.symm z)
    (hr : ∀ i x, (f.atChart i).relation.symm x = (k.atChart i).relation.symm x) :
    f = k := by
  cases m with
  | fixed => exact RawMap.fixed_ext (RingHom.ext he)
  | explicit =>
    apply ReturnChart.explicit_ext he
    · exact fun i => DFunLike.congr_fun (Equiv.symm_bijective.injective (Equiv.ext (hv i)))
    · intro i x y
      have e : (f.atChart i).total = (k.atChart i).total :=
        Equiv.symm_bijective.injective (Equiv.ext (hd i))
      have p := DFunLike.congr_fun e ⟨x, y⟩
      rw [Renaming.total_apply, Renaming.total_apply] at p
      exact (Sigma.mk.inj p).2
    · exact fun i => DFunLike.congr_fun (Equiv.symm_bijective.injective (Equiv.ext (hr i)))

/-- Forward values separate each realization component in either raw mode. -/
private theorem component_eq {A B : Type u} {f g : m.Component A B}
    (h : ∀ x, m.apply f x = m.apply g x) : f = g := by
  cases m with
  | fixed => exact funext h
  | explicit => exact Equiv.ext h

/-- Separation for the signed comparisons of Example 22.2b. Agreement on
both point families determines all six layers before the preservation tests. -/
theorem points_ext (hf : ∀ x, a.forward x = b.forward x) (hr : ∀ y, a.reverse y = b.reverse y) :
    a = b := by
  have h₁ := base_eq hf
  have h₂ := law_eq hf
  have h₃ := context_eq hf
  have h₄ : a.back = b.back := arrows_eq
    (fun i => Reverse.context.inj (hr (.context i)))
    (fun i j x => (Reverse.arrow.inj (hr (.arrow i j x))).2.2)
  rcases a with ⟨f, l, c, g, s, u⟩
  rcases b with ⟨f', l', c', g', s', u'⟩
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  letI := X.basic.data.ring
  letI := Y.basic.data.ring
  have hs : s = s' := raw_eq (g := g)
    (fun x => Forward.coefficient.inj (hf (.coefficient x)))
    (fun i x => eq_of_heq (Reverse.variableName.inj (hr (.variableName i x))).2)
    (fun i z => eq_of_heq (Reverse.datum.inj (hr (.datum i z))).2)
    (fun i x => eq_of_heq (Reverse.relation.inj (hr (.relation i x))).2)
  subst s'
  rcases u with ⟨p, r, w⟩
  rcases u' with ⟨p', r', w'⟩
  have hp : p = p' := funext fun i => component_eq fun x =>
    eq_of_heq (Forward.support.inj (hf (.support i x))).2
  have hr' : r = r' := funext fun i => component_eq fun x =>
    eq_of_heq (Forward.axis.inj (hf (.axis i x))).2
  have hw : w = w' := funext fun i => component_eq fun x =>
    eq_of_heq (Forward.realized.inj (hf (.realized i x))).2
  subst p' r' w'
  rfl

end SHIGURE.Reconstruction.Geometry.SignedMap
