import HigherReconstruction.DiagonalBRTVNativeSizedRightAllTable31

/-! This is the literal closed-arrow to natural strict map in the actual sized right category. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
open DiagonalRight DiagonalTower DiagonalWeights DiagonalNativeSizedRight31 DiagonalTriangle
universe u
variable {k : Type u} [Field k] {Q : Source.{u,u+1,u+1} k}
variable {X Y Z : ModuleR Q} {p q n : ℤ}

def sizedRightNaturalOfClosed31 (f : (sizedRightAllTable31 Q).ZMap X Y 0) : Natural X Y where
  atObj i := {
    app n := f.val.val i n n ⟨zero_add n⟩
    comm n x := by
      have h := maps_d (show (maps X Y).X 0 from f.val) i (zero_add n) x
      rw [show (maps X Y).d 0 f.val = 0 from f.property] at h
      exact sub_eq_zero.mp h.symm }
  natural _ _ _ h g x := f.val.property h (zero_add _) (zero_add _) h g x

theorem sizedRightNaturalOfClosed_read31 (f : (sizedRightAllTable31 Q).ZMap X Y 0) : closedMap (sizedRightNaturalOfClosed31 f) = f.val := by
  apply graded_ext
  intro i q t e x
  obtain ⟨rfl⟩ : q=t := by omega
  rfl

#print axioms sizedRightNaturalOfClosed31
#print axioms sizedRightNaturalOfClosed_read31

end HigherReconstruction.PointRecovery.Morita.NativeSizedDGRight31
end
