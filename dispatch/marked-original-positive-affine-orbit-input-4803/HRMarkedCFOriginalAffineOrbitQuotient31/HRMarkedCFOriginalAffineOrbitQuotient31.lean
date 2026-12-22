import HigherReconstruction.HRMarkedCFOriginalAffineOrbit31

/-! The literal positive affine quotient used to define CF's open
configuration is the given Lean OpenChart, not a model chosen
later to fit a compactification statement. This is the carrier
identification before adding any boundary or analytic structure. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}

def cfOriginalConfAffineSetoid31 : Setoid (CFConfPlus31 K b m) where
  r U V := ∃ p : CFPositiveAffine31 K, cfConfPositiveAffineAct31 p U = V
  iseqv := by
    constructor
    · intro U
      exact (cfOriginalConfAffineOrbit_iff31 U U).mpr rfl
    · intro U V h
      exact (cfOriginalConfAffineOrbit_iff31 V U).mpr ((cfOriginalConfAffineOrbit_iff31 U V).mp h).symm
    · intro U V W h g
      exact (cfOriginalConfAffineOrbit_iff31 U W).mpr
        (((cfOriginalConfAffineOrbit_iff31 U V).mp h).trans ((cfOriginalConfAffineOrbit_iff31 V W).mp g))

def cfOriginalConfAffineOrbitEquiv31 :
    Quotient (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m)) ≃ OpenChart K b m where
  toFun := Quotient.lift cfNormalizeAffine31 (fun U V h => (cfOriginalConfAffineOrbit_iff31 U V).mp h)
  invFun x := Quotient.mk _ (cfRestoreAffine31 ⟨(0,1),zero_lt_one⟩ x)
  left_inv z := Quotient.inductionOn z (fun U => by
    apply Quotient.sound
    exact (cfOriginalConfAffineOrbit_iff31 (cfRestoreAffine31 ⟨(0,1),zero_lt_one⟩
      (cfNormalizeAffine31 U)) U).mpr (cfConfPositiveAffineNormalize_restore31 _ _))
  right_inv x := cfConfPositiveAffineNormalize_restore31 _ x

theorem cfOriginalConfAffineOrbit_read31 (U : CFConfPlus31 K b m) :
    cfOriginalConfAffineOrbitEquiv31
      (Quotient.mk (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m)) U) =
    cfNormalizeAffine31 U := rfl

theorem cfOriginalConfAffineOrbit_inclusion31 (x : OpenChart K b m) :
    (cfOriginalConfAffineOrbitEquiv31 (K:=K) (b:=b) (m:=m)).symm x =
      Quotient.mk (cfOriginalConfAffineSetoid31 (K:=K) (b:=b) (m:=m))
        (cfRestoreAffine31 ⟨(0,1),zero_lt_one⟩ x) := rfl

#print axioms cfOriginalConfAffineOrbit_read31
#print axioms cfOriginalConfAffineOrbit_inclusion31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
