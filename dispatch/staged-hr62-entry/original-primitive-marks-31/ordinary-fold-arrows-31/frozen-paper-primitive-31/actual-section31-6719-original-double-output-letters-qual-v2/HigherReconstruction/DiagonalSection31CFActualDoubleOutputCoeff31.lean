import HigherReconstruction.HHBarUnfoldCliff

/-! Restore the original Laurent letter after doubling, on the very
same native output basis and actual even-to-odd input word. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarCoderivation
variable {k S : Type*} [Field k]

theorem printedCFTwiceGroundCharge31 (w : List (S × ℤ)) :
    charge true (twiceInput w) = 2*(w.map Prod.snd).sum := by
  simp only [charge,step,one_mul]
  induction w with
  | nil => simp [twiceInput]
  | cons x w ih =>
    change 2*x.2+((twiceInput w).map Prod.snd).sum = 2*(x.2+(w.map Prod.snd).sum)
    rw [ih,mul_add]

theorem printedCFDoubleSameCoeff31 (f : HigherReconstruction.BarTriangular.Letters k (S × ℤ)) (y : S × ℤ) :
    double f (y.1,2*y.2) = f y := by
  have hi : Function.Injective (fun z : S × ℤ => (z.1,2*z.2)) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1,by omega⟩
  simpa only [double,Finsupp.lmapDomain_apply] using Finsupp.mapDomain_apply hi f y

#print axioms printedCFTwiceGroundCharge31
#print axioms printedCFDoubleSameCoeff31
end HigherReconstruction.Characteristic.Unfold
