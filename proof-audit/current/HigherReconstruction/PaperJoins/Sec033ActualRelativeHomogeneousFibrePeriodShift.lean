import HigherReconstruction.PaperJoins.Sec033ActualEvenPeriodFrameReindexQResidue
import HigherReconstruction.HHBarElevFiber

/-! Actual homogeneous coordinates under the central-period reindex.
Also constructs the literal shift by degree-two period on original
homogeneous fibres; no change of actual algebra is involved. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
variable {k A : Type*} [Field k]
set_option maxHeartbeats 950000

def relativeFrameFiberEquiv33 (d : Bool) (g : A→ℤ) (n : ℤ) :
    Fiber k (wt d g) n ≃ₗ[k] Fiber k (wt false (relativeBaseGrade33 d g)) n where
  toFun x := ⟨relativeFrameLinear33 d x.val,by
    classical
    apply fiber_iff.mpr
    intro a ha
    change a∈(Finsupp.mapDomain (relativeFrameEquiv33 d) x.val).support at ha
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    subst a
    rw [relativeFrame_grade33]
    exact fiber_iff.mp x.property b hb⟩
  invFun y := ⟨(relativeFrameLinear33 d).symm y.val,by
    classical
    apply fiber_iff.mpr
    intro a ha
    change a∈(Finsupp.mapDomain (relativeFrameEquiv33 d).symm y.val).support at ha
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    subst a
    have h := relativeFrame_grade33 d g ((relativeFrameEquiv33 d).symm b)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans (fiber_iff.mp y.property b hb)⟩
  left_inv x := Subtype.ext ((relativeFrameLinear33 d).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((relativeFrameLinear33 d).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (relativeFrameLinear33 d) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (relativeFrameLinear33 d) r x.val)

/-- The literal u-shift on suspended fibres of degrees n−1 and
(n+2)−1, in either physical Laurent/Clifford convention. -/
def actualTwoPeriodFibreShift33 (d : Bool) (g : A→ℤ) (n : ℤ) :
    Fiber k (wt d g) (n-1) ≃ₗ[k] Fiber k (wt d g) (n+2-1) where
  toFun x := ⟨shift (factor d) x.val,by
    classical
    apply fiber_iff.mpr
    intro a ha
    change a∈(Finsupp.mapDomain (fun b:A×ℤ => (b.1,b.2+factor d)) x.val).support at ha
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    subst a
    have h := fiber_iff.mp x.property b hb
    cases d <;> simp [wt,step,factor] at h ⊢ <;> omega⟩
  invFun y := ⟨shift (-(factor d)) y.val,by
    classical
    apply fiber_iff.mpr
    intro a ha
    change a∈(Finsupp.mapDomain (fun b:A×ℤ => (b.1,b.2+(-(factor d)))) y.val).support at ha
    obtain ⟨b,hb,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
    subst a
    have h := fiber_iff.mp y.property b hb
    cases d <;> simp [wt,step,factor] at h ⊢ <;> omega⟩
  left_inv x := Subtype.ext (by
    change shift (-(factor d)) (shift (factor d) x.val) = x.val
    rw [shift_join,add_neg_cancel,shift_zero])
  right_inv y := Subtype.ext (by
    change shift (factor d) (shift (-(factor d)) y.val) = y.val
    rw [shift_join,neg_add_cancel,shift_zero])
  map_add' x y := Subtype.ext (map_add (shift (factor d)) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (shift (factor d)) r x.val)

theorem relativeForget_shift33 (i : ℤ) (x : Letters k (A×ℤ)) :
    forget (shift i x) = forget x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a r => rw [shift_single,forget_single,forget_single]

#print axioms relativeFrameFiberEquiv33
#print axioms actualTwoPeriodFibreShift33
#print axioms relativeForget_shift33
end HigherReconstruction.Characteristic.Unfold
