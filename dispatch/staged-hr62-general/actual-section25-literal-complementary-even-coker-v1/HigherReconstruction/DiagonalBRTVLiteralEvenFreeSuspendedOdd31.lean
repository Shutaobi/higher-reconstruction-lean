import HigherReconstruction.DiagonalBRTVLiteralEvenCoker31
import HigherReconstruction.DiagonalBRTVLiteralSuspendPart31

/-! The exact suspended odd coordinate change induces a quotient map to
the original even part reduced by the same equation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.Factor
universe u
variable {A : Type u} [CommRing A] {f : A} (Q : Factor A f)

def actualLiteralEvenFromSuspendOdd31 :
    literalShiftFree31 (literalSuspendFactor31 Q) →ₗ[A] actualLiteralEvenFree31 Q := by
  let e := literalSuspendPart31 Q (-1) 0 (by decide)
  refine (LinearMap.range (literalShiftScalar31 (literalSuspendFactor31 Q))).mapQ
    (LinearMap.range (actualLiteralEvenScalar31 Q)) e.toLinearMap ?_
  rintro y ⟨x,rfl⟩
  refine ⟨e x,?_⟩
  change f • e x = e (f • x)
  exact (map_smul e f x).symm

theorem actualLiteralEvenFromSuspendOdd_mk31
    (x : (literalSuspendFactor31 Q).size.part A (-1)) :
    actualLiteralEvenFromSuspendOdd31 Q
        ((LinearMap.range (literalShiftScalar31 (literalSuspendFactor31 Q))).mkQ x) =
      (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ
        (literalSuspendPart31 Q (-1) 0 (by decide) x) := rfl

theorem actualLiteralEvenFromSuspendOdd_bijective31 :
    Function.Bijective (actualLiteralEvenFromSuspendOdd31 Q) := by
  let e := literalSuspendPart31 Q (-1) 0 (by decide)
  constructor
  · apply (injective_iff_map_eq_zero (actualLiteralEvenFromSuspendOdd31 Q)).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := (LinearMap.range (literalShiftScalar31 (literalSuspendFactor31 Q))).mkQ_surjective x
    change actualLiteralEvenFromSuspendOdd31 Q
      ((LinearMap.range (literalShiftScalar31 (literalSuspendFactor31 Q))).mkQ a) = 0 at hx
    rw [actualLiteralEvenFromSuspendOdd_mk31] at hx
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨e.symm b,e.injective ?_⟩
    change e (f • e.symm b) = e a
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact hb
  · intro y
    obtain ⟨b,rfl⟩ := (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ_surjective y
    refine ⟨(LinearMap.range (literalShiftScalar31 (literalSuspendFactor31 Q))).mkQ
      (e.symm b),?_⟩
    rw [actualLiteralEvenFromSuspendOdd_mk31]
    change (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ (e (e.symm b)) =
      (LinearMap.range (actualLiteralEvenScalar31 Q)).mkQ b
    rw [LinearEquiv.apply_symm_apply]

#print axioms actualLiteralEvenFromSuspendOdd_mk31
#print axioms actualLiteralEvenFromSuspendOdd_bijective31

end HigherReconstruction.PointRecovery.Morita.Z2.Factor
end
