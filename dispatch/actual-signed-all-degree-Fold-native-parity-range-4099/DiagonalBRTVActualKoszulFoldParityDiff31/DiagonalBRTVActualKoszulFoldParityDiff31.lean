import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityHom31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldSignedHom31

/-! The native curved commutator on the actual parity ranges of the
original finite-projective folded factorization, in every degree.
All signs and parity shifts are read without choosing bases. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem foldParityRangeHom_curved31 {n : ℤ} {f : Homogeneous A.base B.base n}
    (hf : f ∈ actualKoszulCohsHom31 A B n) (p : ℤ) :
    foldParityRangeHom31 (delta n f) p (p+(n+1)) rfl =
      (foldParityRangeD31 B (p+n) (p+(n+1)) (by rw [add_assoc])).comp
        (foldParityRangeHom31 f p (p+n) rfl) -
      degreeSign (P k I) n •
        (foldParityRangeHom31 f (p+1) (p+(n+1)) (by
          congr 1
          omega)).comp (foldParityRangeD31 A p (p+1) rfl) :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (foldTotalCohs_curved31 hf) x.val)

#print axioms foldParityRangeHom_curved31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
