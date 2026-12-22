import HigherReconstruction.DiagonalBRTVNativeHomogeneousHeadNormalize31
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVNativeFinitePerfectHeads31

/-! A finite family of *all degrees* of closed native perfect heads
is killed by one composite of actual perfect-cone generators. The
returned primitive has the original source and the original head degree
minus one; no shift remains in the conclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory
universe u
variable {R : Type u} [CommRing R]

theorem nativeHeadFromZeroPrimitive31 {A B C : BoundedCoh R} {q : ℤ}
    (s : Homogeneous B C 0) (f : Homogeneous A B q)
    (a : Homogeneous (nativeShift31 A (-q)) C (-1))
    (ha : delta (-1) a = compose s (nativeHeadAsDegreeZero31 f)) :
    ∃ b : Homogeneous A C (q-1),
      regrade (show (q-1)+1=q by omega) (delta (q-1) b) =
        regrade (add_zero q) (compose s f) := by
  refine ⟨regrade (show -(-q)+(-1)=q-1 by omega) (compose a (nativeShiftIn31 A (-q))), ?_⟩
  rw [nativeHeadDelta_regrade31,nativeHeadRegrade_trans31,delta_compose,ha,nativeShiftIn31_closed]
  simpa only [nativeHeadCompose_zeroRight31,nativeHeadRegrade_zero31,smul_zero,add_zero,
    nativeHeadRegrade_trans31] using nativeHeadNormalizedPost_restore31 s f

structure NativePerfectGradedHead31 (Y : BoundedCoh R) where
  source : BoundedCoh R
  degree : ℤ
  arrow : Homogeneous source Y degree
  closed : delta degree arrow = 0
  perfect : nativePerfectK31 R source

def nativePerfectGradedHead_asZero31 {Y : BoundedCoh R} (f : NativePerfectGradedHead31 Y) :
    NativePerfectHead31 Y :=
  ⟨nativeShift31 f.source (-f.degree),
    chainFromCycle (nativeHeadAsDegreeZero31 f.arrow)
      (nativeHeadAsDegreeZero_closed31 f.arrow f.closed),
    nativePerfectK_shift31 (-f.degree) f.perfect⟩

theorem nativeFinitePerfectGradedHeads_clear31 (n : ℕ) (Y : BoundedCoh R)
    (heads : Fin n → NativePerfectGradedHead31 Y) :
    ∃ (Z : BoundedCoh R) (s : Y ⟶ Z),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
      ∀ i : Fin n, ∃ h : Homogeneous (heads i).source Z ((heads i).degree-1),
        regrade (show ((heads i).degree-1)+1=(heads i).degree by omega)
          (delta ((heads i).degree-1) h) =
        regrade (add_zero (heads i).degree)
          (compose (ofChain (A:=Y) (B:=Z) s).val (heads i).arrow) := by
  obtain ⟨Z,s,hs,hClear⟩ := nativeFinitePerfectHeads_clear31 n Y
    (fun j => nativePerfectGradedHead_asZero31 (heads j))
  refine ⟨Z,s,hs,?_⟩
  intro i
  let f := heads i
  let f₀ := nativePerfectGradedHead_asZero31 f
  obtain ⟨a,ha⟩ := (nativeHeadNull_iff31 (f₀.arrow ≫ s)).mp (hClear i)
  have ha' : delta (-1) a = compose (ofChain (A:=Y) (B:=Z) s).val
      (nativeHeadAsDegreeZero31 f.arrow) :=
    ha.trans (ofChain_comp (A:=f₀.source) (B:=Y) (C:=Z) s f₀.arrow)
  exact nativeHeadFromZeroPrimitive31 (ofChain (A:=Y) (B:=Z) s).val f.arrow a ha'

#print axioms nativeHeadFromZeroPrimitive31
#print axioms nativePerfectGradedHead_asZero31
#print axioms nativeFinitePerfectGradedHeads_clear31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
