import HigherReconstruction.DiagonalBRTVBoundedHomUnit

/-!
The actual signed integral shifts of every native bounded coherent
complex. The two degree-displaced identity maps use only the specified
component transports. Bounds and finiteness are inherited termwise.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Cochain)
universe u
variable {R : Type u} [CommRing R]

private theorem shiftDiffIndex31 (i n : ℤ) : (i+n)+1=(i+1)+n := by omega

def nativeShift31 (A : BoundedCoh R) (n : ℤ) : BoundedCoh R where
  cochain := {
    X := fun i => A.cochain.X (i+n)
    d := fun i => degreeSign R n •
      (castComponent A (shiftDiffIndex31 i n)).comp (A.cochain.d (i+n))
    dd := by
      intro i x
      change degreeSign R n • castComponent A (shiftDiffIndex31 (i+1) n)
        (A.cochain.d ((i+1)+n) (degreeSign R n •
          castComponent A (shiftDiffIndex31 i n) (A.cochain.d (i+n) x))) = 0
      simp only [map_smul,castComponent_d,castComponent_trans,Cochain.dd,map_zero,smul_zero] }
  finiteTerm i := A.finiteTerm (i+n)
  lower := A.lower-n
  upper := A.upper-n
  outside := by
    intro i h
    change (i < A.lower - n ∨ A.upper - n < i) at h
    exact A.outside (i+n) (by omega)

theorem nativeShift31_cast (A : BoundedCoh R) (n : ℤ) {i j : ℤ} (e : i=j)
    (x : A.cochain.X (i+n)) :
    castComponent (nativeShift31 A n) e x =
      castComponent A (congrArg (fun t : ℤ => t+n) e) x := by
  cases e
  rfl

private theorem nativeShiftInIndex31 (i n : ℤ) : i=(target i (-n))+n := by
  rw [target_eq]
  omega

def nativeShiftOut31 (A : BoundedCoh R) (n : ℤ) : Homogeneous (nativeShift31 A n) A n :=
  fun i => castComponent A (target_eq i n).symm

def nativeShiftIn31 (A : BoundedCoh R) (n : ℤ) : Homogeneous A (nativeShift31 A n) (-n) :=
  fun i => castComponent A (nativeShiftInIndex31 i n)

private theorem nativeShiftSign_sq31 (n : ℤ) : degreeSign R n * degreeSign R n = 1 := by
  by_cases hn : n % 2 = 0
  · simp [degreeSign,hn]
  · simp [degreeSign,hn]

private theorem nativeShiftSign_neg31 (n : ℤ) : degreeSign R (-n) = degreeSign R n := by
  by_cases hn : n % 2 = 0
  · have h' : (-n) % 2 = 0 := by omega
    unfold degreeSign
    rw [if_pos h', if_pos hn]
  · have h' : (-n) % 2 ≠ 0 := by omega
    unfold degreeSign
    rw [if_neg h', if_neg hn]

theorem nativeShiftOut31_closed (A : BoundedCoh R) (n : ℤ) :
    delta n (nativeShiftOut31 A n) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  rw [delta_eval]
  change castComponent A (postDegree i n) (A.cochain.d (target i n)
      (castComponent A (target_eq i n).symm x)) -
    degreeSign R n • castComponent A (preDegree i n)
      (castComponent A (target_eq (i+1) n).symm
        (degreeSign R n • castComponent A (shiftDiffIndex31 i n) (A.cochain.d (i+n) x))) = 0
  simp only [castComponent_d,castComponent_trans,map_smul,smul_smul,nativeShiftSign_sq31,one_smul,
    sub_self]

theorem nativeShiftIn31_closed (A : BoundedCoh R) (n : ℤ) :
    delta (-n) (nativeShiftIn31 A n) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  rw [delta_eval]
  change castComponent (nativeShift31 A n) (postDegree i (-n))
      (degreeSign R n • castComponent A (shiftDiffIndex31 (target i (-n)) n)
        (A.cochain.d (target i (-n)+n) (castComponent A (nativeShiftInIndex31 i n) x))) -
    degreeSign R (-n) • castComponent (nativeShift31 A n) (preDegree i (-n))
      (castComponent A (nativeShiftInIndex31 (i+1) n) (A.cochain.d i x)) = 0
  simp only [nativeShift31_cast,castComponent_d,castComponent_trans,map_smul,nativeShiftSign_neg31,
    sub_self]

#print axioms nativeShift31
#print axioms nativeShiftOut31_closed
#print axioms nativeShiftIn31_closed
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
