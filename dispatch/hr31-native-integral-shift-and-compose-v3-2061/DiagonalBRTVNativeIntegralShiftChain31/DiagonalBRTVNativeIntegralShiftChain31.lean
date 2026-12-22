import HigherReconstruction.DiagonalBRTVNativeBoundedShift31

/-! Native signed shift acts on the actual chain maps and preserves
their elementwise Quasi property in every integral degree. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower (Chain Quasi)
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

private theorem nativeShiftSuccIndex31 (i n : ℤ) : (i+n)+1 = (i+1)+n := by omega

private theorem nativeShiftCastLoopForMap31 (A : BoundedCoh R) {i : ℤ} (e : i=i)
    (x : A.cochain.X i) : castComponent A e x = x := rfl

private theorem nativeShiftSignSqForMap31 (n : ℤ) : degreeSign R n * degreeSign R n = 1 := by
  by_cases h : n % 2 = 0
  · simp [degreeSign,h]
  · simp [degreeSign,h]

private theorem shiftedMapPastCast31 (g : Chain A.cochain B.cochain) {i j : ℤ} (e : i=j)
    (x : A.cochain.X i) :
    g.app j (castComponent A e x) = castComponent B e (g.app i x) := by
  cases e
  rfl

private theorem nativeShiftDForMap31 (A : BoundedCoh R) (n i : ℤ)
    (x : A.cochain.X (i+n)) :
    (nativeShift31 A n).cochain.d i x =
      degreeSign R n • castComponent A (nativeShiftSuccIndex31 i n) (A.cochain.d (i+n) x) :=
  rfl

def nativeShiftChain31 (g : Chain A.cochain B.cochain) (n : ℤ) :
    Chain (nativeShift31 A n).cochain (nativeShift31 B n).cochain where
  app i := g.app (i+n)
  comm i x := by
    change degreeSign R n • castComponent B (nativeShiftSuccIndex31 i n)
        (B.cochain.d (i+n) (g.app (i+n) x)) =
      g.app ((i+1)+n) (degreeSign R n • castComponent A (nativeShiftSuccIndex31 i n)
        (A.cochain.d (i+n) x))
    rw [map_smul,g.comm,shiftedMapPastCast31]

theorem nativeShiftZeroDifferential31 (A : BoundedCoh R) (n i : ℤ)
    (x : A.cochain.X (i+n)) :
    (nativeShift31 A n).cochain.d i x = 0 ↔ A.cochain.d (i+n) x = 0 := by
  rw [nativeShiftDForMap31]
  constructor
  · intro h
    have h' := congrArg (fun y : A.cochain.X ((i+1)+n) =>
      degreeSign R n • castComponent A (nativeShiftSuccIndex31 i n).symm y) h
    simpa only [map_smul,smul_smul,nativeShiftSignSqForMap31,one_smul,castComponent_trans,
      nativeShiftCastLoopForMap31,map_zero,smul_zero] using h'
  · intro h
    rw [h,map_zero,smul_zero]

theorem nativeShiftChain31_quasi (g : Chain A.cochain B.cochain) (n : ℤ) (hg : Quasi g) :
    Quasi (nativeShiftChain31 g n) := by
  constructor
  · intro i y hy
    let e := nativeShiftSuccIndex31 i n
    let y' := castComponent B e.symm y
    have hy' : B.cochain.d ((i+n)+1) y' = 0 := by
      change B.cochain.d ((i+n)+1) (castComponent B e.symm y) = 0
      rw [castComponent_d,(nativeShiftZeroDifferential31 B n (i+1) y).mp hy,map_zero]
    obtain ⟨x,hx,w,hw⟩ := hg.lift (i+n) y' hy'
    refine ⟨castComponent A e x, ?_, degreeSign R n • w, ?_⟩
    · apply (nativeShiftZeroDifferential31 A n (i+1) _).mpr
      rw [castComponent_d,hx,map_zero]
    · change @Add.add (B.cochain.X ((i+1)+n)) _
        (g.app ((i+1)+n) (castComponent A e x))
        ((nativeShift31 B n).cochain.d i (degreeSign R n • w)) = y
      rw [shiftedMapPastCast31,nativeShiftDForMap31]
      simp only [map_smul,smul_smul,nativeShiftSignSqForMap31,one_smul]
      change castComponent B e (g.app ((i+n)+1) x) +
        castComponent B e (B.cochain.d (i+n) w) = y
      calc
        _ = castComponent B e (g.app ((i+n)+1) x + B.cochain.d (i+n) w) :=
          (map_add (castComponent B e) _ _).symm
        _ = castComponent B e y' := congrArg (castComponent B e) hw
        _ = y :=
          (castComponent_trans B e.symm e y).trans (nativeShiftCastLoopForMap31 B _ y)
  · rintro i x hx ⟨w,hw⟩
    let e := nativeShiftSuccIndex31 i n
    let x' := castComponent A e.symm x
    have hx' : A.cochain.d ((i+n)+1) x' = 0 := by
      change A.cochain.d ((i+n)+1) (castComponent A e.symm x) = 0
      rw [castComponent_d,(nativeShiftZeroDifferential31 A n (i+1) x).mp hx,map_zero]
    have hw' : B.cochain.d (i+n) (degreeSign R n • w) = g.app ((i+n)+1) x' := by
      have t := congrArg (fun y : B.cochain.X ((i+1)+n) => castComponent B e.symm y) hw
      change castComponent B e.symm ((nativeShift31 B n).cochain.d i w) =
        castComponent B e.symm (g.app ((i+1)+n) x) at t
      rw [nativeShiftDForMap31] at t
      simpa only [map_smul,castComponent_trans,nativeShiftCastLoopForMap31,
        shiftedMapPastCast31,x'] using t
    obtain ⟨a,ha⟩ := hg.detect (i+n) x' hx' ⟨degreeSign R n • w,hw'⟩
    refine ⟨degreeSign R n • a, ?_⟩
    change (nativeShift31 A n).cochain.d i (degreeSign R n • a) = x
    rw [nativeShiftDForMap31]
    simp only [map_smul,smul_smul,nativeShiftSignSqForMap31,one_smul,ha,x',
      castComponent_trans,nativeShiftCastLoopForMap31]

#print axioms nativeShiftChain31
#print axioms nativeShiftZeroDifferential31
#print axioms nativeShiftChain31_quasi
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
