import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import HigherReconstruction.DiagonalBRTVNativeBoundedShift31

/-! The actual signed integral shift of a bounded K(P,F)-module.
It keeps the existing native shifted complex, and transports the
given ε-action multiplied by the same shift sign as the differential.
Both h²=0 and dh=F are verified on those actual terms. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)

theorem action_h_cast31 {i j : ℤ} (e : i=j) (x : A.base.cochain.X i) :
    A.action.h j (castComponent A.base e x) =
      castComponent A.base (congrArg (fun t : ℤ => target t (-1)) e) (A.action.h i x) := by
  cases e
  rfl

private theorem shiftHIndex31 (i n : ℤ) : target (i+n) (-1) = target i (-1)+n := by
  simp only [target_eq]
  omega

private theorem shiftDIndex31 (i n : ℤ) : (i+n)+1 = (i+1)+n := by omega

private theorem shiftHResultIndex31 (i n q : ℤ) : target (i+n) q = target i q+n := by
  simp only [target_eq]
  omega

private theorem nativeKoszulShift_signsq31 (n : ℤ) :
    degreeSign (P k I) n * degreeSign (P k I) n = 1 := by
  by_cases hn : n % 2 = 0
  · simp [degreeSign,hn]
  · simp [degreeSign,hn]

def nativeKoszulShiftH31 (n : ℤ) :
    Homogeneous (nativeShift31 A.base n) (nativeShift31 A.base n) (-1) :=
  fun i => degreeSign (P k I) n •
    (castComponent A.base (shiftHIndex31 i n)).comp (A.action.h (i+n))

theorem nativeKoszulShift_hsq31 (n : ℤ) :
    compose (A.nativeKoszulShiftH31 n) (A.nativeKoszulShiftH31 n) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  have hx : castComponent A.base (compDegree (i+n) (-1) (-1))
      (A.action.h (target (i+n) (-1)) (A.action.h (i+n) x)) = 0 :=
    LinearMap.congr_fun (congrFun A.action.hsq (i+n)) x
  have hh := congrArg (castComponent A.base (shiftHResultIndex31 i n ((-1:ℤ)+(-1)))) hx
  simp only [castComponent_trans,map_zero] at hh
  change castComponent (nativeShift31 A.base n) (compDegree i (-1) (-1))
    (degreeSign (P k I) n • castComponent A.base (shiftHIndex31 (target i (-1)) n)
      (A.action.h (target i (-1)+n)
        (degreeSign (P k I) n • castComponent A.base (shiftHIndex31 i n) (A.action.h (i+n) x)))) = 0
  simp only [nativeShift31_cast,map_smul,action_h_cast31,castComponent_trans,hh,smul_zero]

theorem nativeKoszulShift_dh31 (n : ℤ) :
    delta (-1) (A.nativeKoszulShiftH31 n) =
      F • idHom (nativeShift31 A.base n) := by
  funext i
  apply LinearMap.ext
  intro x
  have hx : castComponent A.base (postDegree (i+n) (-1))
      (A.base.cochain.d (target (i+n) (-1)) (A.action.h (i+n) x)) -
      degreeSign (P k I) (-1) • castComponent A.base (preDegree (i+n) (-1))
        (A.action.h ((i+n)+1) (A.base.cochain.d (i+n) x)) = F • x :=
    LinearMap.congr_fun (congrFun A.action.dh (i+n)) x
  have hh := congrArg (castComponent A.base (shiftHResultIndex31 i n ((-1:ℤ)+1))) hx
  simp only [map_sub,map_smul,castComponent_trans] at hh
  change castComponent (nativeShift31 A.base n) (postDegree i (-1))
      (degreeSign (P k I) n • castComponent A.base (shiftDIndex31 (target i (-1)) n)
        (A.base.cochain.d (target i (-1)+n)
          (degreeSign (P k I) n • castComponent A.base (shiftHIndex31 i n)
            (A.action.h (i+n) x)))) -
    degreeSign (P k I) (-1) • castComponent (nativeShift31 A.base n) (preDegree i (-1))
      (degreeSign (P k I) n • castComponent A.base (shiftHIndex31 (i+1) n)
        (A.action.h ((i+1)+n)
          (degreeSign (P k I) n • castComponent A.base (shiftDIndex31 i n)
            (A.base.cochain.d (i+n) x)))) = F • x
  have hs (z : A.base.cochain.X (target i ((-1:ℤ)+1)+n)) :
      degreeSign (P k I) n • (degreeSign (P k I) n • z) = z := by
    rw [smul_smul,nativeKoszulShift_signsq31,one_smul]
  simp only [nativeShift31_cast,map_smul,castComponent_d,action_h_cast31,castComponent_trans,hs]
  exact hh

def nativeKoszulShift31 (n : ℤ) : KoszulBounded31 F where
  base := nativeShift31 A.base n
  action := ⟨A.nativeKoszulShiftH31 n,A.nativeKoszulShift_hsq31 n,A.nativeKoszulShift_dh31 n⟩

#print axioms action_h_cast31
#print axioms nativeKoszulShift_hsq31
#print axioms nativeKoszulShift_dh31
#print axioms nativeKoszulShift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
