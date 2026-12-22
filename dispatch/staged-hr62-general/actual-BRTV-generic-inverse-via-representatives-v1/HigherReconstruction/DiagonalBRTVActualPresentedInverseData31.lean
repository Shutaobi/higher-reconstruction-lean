import HigherReconstruction.DiagonalBRTVActualArrowSquareMate31

/-! Abstract the two exact arrow squares before elaborating the
concrete literal H⁰ category. The representatives do not have to
form a category, and the chosen intermediate arrows are not
assumed to descend to the quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory
universe u v w z r
variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{z} D]
variable (B : C ⥤ D) (G : D ⥤ C)

structure ActualPresentedInverseData31 where
  Rep : C → C → Type r
  cls {X Y : C} : Rep X Y → (X ⟶ Y)
  surj (X Y : C) : Function.Surjective (cls (X:=X) (Y:=Y))
  mid : C → D
  step {X Y : C} : Rep X Y → (mid X ⟶ mid Y)
  aug (X : C) : mid X ≅ B.obj X
  fold (X : C) : G.obj (mid X) ≅ X
  augSq {X Y : C} (x : Rep X Y) :
    actualArrowSquare31 (step x) (aug X).hom (aug Y).hom (B.map (cls x))
  foldSq {X Y : C} (x : Rep X Y) :
    actualArrowSquare31 (G.map (step x)) (fold X).hom (fold Y).hom (cls x)

variable {B G}
def ActualPresentedInverseData31.inverseLaw (p : ActualPresentedInverseData31 B G) :
    B ⋙ G ≅ 𝟭 C := by
  refine NatIso.ofComponents (fun X => G.mapIso (p.aug X).symm ≪≫ p.fold X) ?_
  intro X Y f
  obtain ⟨x,rfl⟩ := p.surj X Y f
  exact actualArrowSquare_join31
    (actualArrowSquare_mapFunctor31 G (actualArrowSquare_reverseIsos31 (p.aug X) (p.aug Y) (p.augSq x)))
    (p.foldSq x)

#print axioms ActualPresentedInverseData31
#print axioms ActualPresentedInverseData31.inverseLaw
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
