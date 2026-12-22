import HigherReconstruction.LDTransfer
import HigherReconstruction.LEUnit

/-! A live vertex has a genuine nonzero cohomology unit. In any
marked strict projection the designated basis unit has exactly this class. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
universe u
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 3200
variable {k : Type u} [Field k] {X Y : Live k}

def idCycle (X : Live k) : Cy X 0 := ⟨1,X.val.valid.unit,X.val.d_one⟩

theorem unitClass (X : Live k) :
    (At.boundaries X.val.W X.val.d 0).mkQ (idCycle X) ≠ 0 := by
  intro h
  obtain ⟨u,hu,du⟩ := (At.zero_iff _).mp h
  change X.val.d u = 1 at du
  have zero (x : COS.H X.val 0) : x = 0 := by
    obtain ⟨z,rfl⟩ := (At.boundaries X.val.W X.val.d 0).mkQ_surjective x
    apply (At.zero_iff _).mpr
    have hz : z.val ∈ X.val.W 0 := z.property.1
    have dz : X.val.d z.val = 0 := z.property.2
    refine ⟨u*z.val, ?_, ?_⟩
    · simpa only [add_zero] using X.val.valid.product hu hz
    · rw [X.val.valid.leibniz hu,dz,du,mul_zero,smul_zero,add_zero,one_mul]
  obtain ⟨x,y,hxy⟩ := X.property
  exact hxy ((zero x).trans (zero y).symm)

variable {Q : Frame X} {P : Coordinates X}

theorem Down.unit_class (U : Down P Q) :
    Q.mark (Finsupp.single Q.unit 1) =
      DFinsupp.single 0 ((At.boundaries X.val.W X.val.d 0).mkQ (idCycle X)) := by
  have h := U.read 0 (idCycle X)
  have e : P.r.symm (idCycle X).val = Finsupp.single P.u 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact P.actual_unit.symm
  rw [e,unary_single,U.strict.unit] at h
  exact (Q.mark.eq_symm_apply.mp h)

#print axioms idCycle
#print axioms unitClass
#print axioms Down.unit_class
end HigherReconstruction.HHPrimitive.Anchor.Local
end
