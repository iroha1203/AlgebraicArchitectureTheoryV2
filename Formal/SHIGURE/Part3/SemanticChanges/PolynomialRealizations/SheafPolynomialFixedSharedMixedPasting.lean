import Mathlib.CategoryTheory.NatIso

/-! # Pasting along the two refixes in the supported coefficient square

The relation between the two routes is tested before the first refix. On
this side the coefficient compositor is the original one. Naturality of the
second comparison moves the first refix past that comparison.
-/

namespace SHIGURE.PolynomialRealizations.FixedShared

open CategoryTheory

/-- Substitute the ambient context comparison into the square for a refixed arrow. -/
theorem readMixedArrow {C : Type*} [Category* C] {A B D E : C}
    {a : A ⟶ B} {b : B ⟶ E} {c c' : A ⟶ D} {d : D ⟶ E}
    (square : a ≫ b = c ≫ d) (read : c = c') :
    a ≫ b = c' ≫ d :=
  square.trans (congrArg (fun k => k ≫ d) read)

/-- A mixed unit square follows from the two unit squares at its endpoints. -/
theorem refixedContextUnit {C D : Type*} [Category* C] [Category* D]
    (R : D ⥤ C) {A B : C} {X Y Z : D}
    (a : A ≅ B) (b : X ⟶ Y) (c : B ⟶ R.obj Y) (v : Y ⟶ Z) (u : B ⟶ R.obj Z)
    {native : A ⟶ R.obj X} {vu : X ⟶ Z} {uu : A ⟶ R.obj Z}
    (read : a.hom ≫ c = native ≫ R.map b)
    (readV : b ≫ v = vu) (readU : a.hom ≫ u = uu)
    (nativeSquare : native ≫ R.map vu = uu) :
    c ≫ R.map v = u := by
  apply (Iso.cancel_iso_hom_left a _ _).1
  rw [← Category.assoc, read, Category.assoc, ← R.map_comp, readV, nativeSquare, readU]

/-- Paste the two mixed comparisons through both successive refixes.
The upper and lower compositors are allowed to be nontrivial maps. -/
theorem refixedContextTower {C D E H : Type*}
    [Category* C] [Category* D] [Category* E] [Category* H]
    (P : D ⥤ C) (R : H ⥤ E) (F : C ⥤ E) (G : D ⥤ H)
    (χ : P ⋙ F ⟶ G ⋙ R)
    {A B : C} {X Y : D} {L L₁ M M₁ : E} {N O O₁ : H}
    (a : A ≅ B) (b : X ⟶ Y) (l : F.obj B ≅ L) (r : G.obj Y ⟶ N)
    (l' : F.obj (P.obj Y) ⟶ L₁) (m : M ⟶ M₁) (o : O ⟶ O₁)
    (c : B ⟶ P.obj Y) (d : L₁ ⟶ R.obj N) (e : M₁ ⟶ R.obj O₁)
    (k : L ⟶ L₁) (t : L ⟶ M₁) (u : N ⟶ O₁)
    {c₀ : A ⟶ P.obj X} {e₀ : M ⟶ R.obj O} {t₀ : F.obj A ⟶ M} {u₀ : G.obj X ⟶ O}
    (upper : (F.map a.hom ≫ l.hom) ≫ t = t₀ ≫ m)
    (lower : (G.map b ≫ r) ≫ u = u₀ ≫ o)
    (first : a.hom ≫ c = c₀ ≫ P.map b)
    (second : l' ≫ d = χ.app Y ≫ R.map r)
    (direct : m ≫ e = e₀ ≫ R.map o)
    (natural : F.map c ≫ l' = l.hom ≫ k)
    (native : t₀ ≫ e₀ = F.map c₀ ≫ χ.app X ≫ R.map u₀) :
    t ≫ e = k ≫ d ≫ R.map u := by
  have slide : F.map (P.map b) ≫ χ.app Y = χ.app X ≫ R.map (G.map b) :=
    χ.naturality b
  apply (Iso.cancel_iso_hom_left (F.mapIso a ≪≫ l) _ _).1
  change (F.map a.hom ≫ l.hom) ≫ t ≫ e = (F.map a.hom ≫ l.hom) ≫ k ≫ d ≫ R.map u
  calc
    _ = (t₀ ≫ e₀) ≫ R.map o := by
      rw [← Category.assoc, upper, Category.assoc, direct, Category.assoc]
    _ = F.map c₀ ≫ χ.app X ≫ R.map ((G.map b ≫ r) ≫ u) := by
      rw [lower, native, Functor.map_comp, Category.assoc, Category.assoc]
    _ = F.map (c₀ ≫ P.map b) ≫ χ.app Y ≫ R.map r ≫ R.map u := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun z => F.map c₀ ≫ z ≫ R.map r ≫ R.map u) slide.symm
    _ = _ := by
      rw [← first, Functor.map_comp, Category.assoc, ← Category.assoc (χ.app Y), ← second, Category.assoc l',
        ← Category.assoc (F.map c), natural]
      simp only [Category.assoc]

end SHIGURE.PolynomialRealizations.FixedShared
