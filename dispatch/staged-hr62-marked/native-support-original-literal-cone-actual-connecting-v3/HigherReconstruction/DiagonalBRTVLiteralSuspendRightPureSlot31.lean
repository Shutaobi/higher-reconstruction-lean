import HigherReconstruction.DiagonalBRTVLiteralSuspendFactor31

/-! Pure matrix parity: the identical entry matrix into the actual
weight-plus-one suspended target has degree one lower. There is no
table, differential, or semilinear instance in this proof. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u
variable {A : Type u} [CommRing A] {f : A} (U Q : Factor A f)

def literalSuspendRightOnSlots31 (p : ℤ) (x : U.size.entries Q.size A (p+1)) :
    U.size.entries (Factor.literalSuspendShape31 Q) A p := by
  refine ⟨x.val,?_⟩
  apply (U.size.parity (Factor.literalSuspendShape31 Q) A _ p).mpr
  intro i j h
  apply (U.size.parity Q.size A _ (p+1)).mp x.property i j
  change (p+(Q.size.w i+1))%2 ≠ U.size.w j%2 at h
  omega

theorem literalSuspendRightOnSlots_val31 (p : ℤ) (x : U.size.entries Q.size A (p+1)) :
    (literalSuspendRightOnSlots31 U Q p x).val=x.val := rfl

#print axioms literalSuspendRightOnSlots31
#print axioms literalSuspendRightOnSlots_val31
end HigherReconstruction.PointRecovery.Morita.Z2
end
