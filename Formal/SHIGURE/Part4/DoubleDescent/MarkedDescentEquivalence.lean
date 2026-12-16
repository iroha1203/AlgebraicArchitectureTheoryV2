import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentLift
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentFull

/-! # Effective descent of the marked records of Theorem 10.8 -/

noncomputable section
namespace SHIGURE.MarkedDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {C : Type u} [Groupoid.{v} C] {D : Type w} [Groupoid.{t} D]
  {M : Type i} [Category.{j} M] {N : Type k} [Category.{l} N]
  {F : C ⥤ M} {G : D ⥤ N} {R : C ⥤ D} {S : M ⥤ N}
  (e : R ⋙ G ≅ F ⋙ S) {a : M} {b : N} (δ : S.obj a ≅ b)
  [S.Full] [S.Faithful]

/-- Choosing a preimage only on records suffices to lift all marked objects. -/
theorem essSurj [R.EssSurj] : (restrict e δ).EssSurj where
  mem_essImage X :=
    let A := recover e δ X (choose R X.fst)
    ⟨A.obj, ⟨A.localIso⟩⟩

/-- The actual endpoint-fiber functor of Chapter 8 is an equivalence. -/
theorem isEquivalence [R.IsEquivalence] : (restrict e δ).IsEquivalence where
  full := full e δ
  faithful := faithful e δ
  essSurj := essSurj e δ

end SHIGURE.MarkedDescent
