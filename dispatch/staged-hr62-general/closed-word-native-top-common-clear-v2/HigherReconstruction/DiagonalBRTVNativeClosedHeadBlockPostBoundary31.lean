import HigherReconstruction.DiagonalBRTVNativeClosedHeadBlockFinite31
import HigherReconstruction.DiagonalBRTVNativeFinitePerfectGradedHeads31
import HigherReconstruction.DiagonalBRTVNativeZeroPostChain31

/-! A common actual perfect-cone denominator makes the whole highest
internally closed word block exact. The denominator and the resulting
primitive retain the original objects and exact word length. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh CategoryTheory
open scoped TensorProduct DirectSum
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R

private def nativeBlockStoredClosedHead31 {A B : BoundedCoh R} {n : ℕ} {p : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n p) :
    Homogeneous j.1.val B (j.2.atPos.p+1) :=
  (show ULift.{u+1,u} (Homogeneous j.1.val B (j.2.atPos.p+1)) from j.2.left).down

def nativeBlockActualClosedHead31 {A B : BoundedCoh R} {n : ℕ} {p : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n p) :
    Homogeneous j.1.val B (p+1-j.2.atPos.q) :=
  regrade (nativeHeadTotalDegree31 j.2.atPos) (nativeBlockStoredClosedHead31 k j)

theorem nativeBlockActualClosedHead_closed31 {A B : BoundedCoh R} {n : ℕ} {p : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n p) :
    delta (p+1-j.2.atPos.q) (nativeBlockActualClosedHead31 k j) = 0 := by
  have h := (nativeHeadSuspensionInternal_d31 k K j.2.atPos.p
    (nativeBlockStoredClosedHead31 k j)).symm.trans j.2.left_closed
  have hh : delta (j.2.atPos.p+1) (nativeBlockStoredClosedHead31 k j) = 0 := congrArg ULift.down h
  rw [nativeBlockActualClosedHead31,nativeHeadDelta_regrade31,hh,nativeHeadRegrade_zero31]

theorem nativeClosedHeadBlockTerm_actual31 {A B : BoundedCoh R} {n : ℕ} {p : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n p) :
    nativeClosedHeadBlockTerm31 k K A B n j =
      layerIn k K (A:=A) (B:=B) n p (j.1,j.2.atPos.q)
        (ULift.up (nativeBlockActualClosedHead31 k j) ⊗ₜ[k] j.2.right) :=
  nativeHeadTotalIn_pure31 k K A B n j.1 j.2.atPos
    (nativeBlockStoredClosedHead31 k j) j.2.right

def nativeBlockClosedHead_asGraded31 {A B : BoundedCoh R} {n : ℕ} {p : ℤ}
    (j : NativeClosedHeadTerm31 k K A B n p) : NativePerfectGradedHead31 B :=
  ⟨j.1.val,p+1-j.2.atPos.q,nativeBlockActualClosedHead31 k j,nativeBlockActualClosedHead_closed31 k j,
    j.1.property⟩

theorem nativeClosedHeadBlock_postBoundary31 (A B : BoundedCoh R) (n : ℕ) (q : ℤ)
    (z : (block k K A (n+1) B (q+1) : Type (u+1)))
    (hz : internalN k K A (n+1) B (q+1) z = 0) :
    ∃ (C : BoundedCoh R) (s : B ⟶ C),
      IsIso ((qAc R ⋙ qPerf31 R).map s) ∧
      ∃ w : (block k K A (n+1) C q : Type (u+1)),
        internalN k K A (n+1) C q w =
          nativeZeroPostBlock31 k K (ofChain (A:=B) (B:=C) s).val (n+1) (q+1) z := by
  classical
  obtain ⟨t,c,z₀,hz₀⟩ := nativeClosedHeadBlock_finite31 k K A B n q z hz
  let e := Fintype.equivFin {j : NativeClosedHeadTerm31 k K A B n (q+1) // j ∈ t}
  let heads : Fin (Fintype.card {j : NativeClosedHeadTerm31 k K A B n (q+1) // j ∈ t}) →
      NativePerfectGradedHead31 B :=
    fun i => nativeBlockClosedHead_asGraded31 k (e.symm i).val
  obtain ⟨C,s,hs,hClear⟩ := nativeFinitePerfectGradedHeads_clear31 _ B heads
  let g := ofChain (A:=B) (B:=C) s
  let P := nativeZeroPostBlock31 k K (A:=A) g.val (n+1) (q+1)
  let J := LinearMap.range (internalN k K A (n+1) C q)
  have hterm : ∀ j ∈ t, P (nativeClosedHeadBlockTerm31 k K A B n j) ∈ J := by
    intro j hj
    let P' (f : NativePerfectGradedHead31 B) : Prop :=
      ∃ a : Homogeneous f.source C (f.degree-1),
        regrade (show (f.degree-1)+1=f.degree by omega) (delta (f.degree-1) a) =
          regrade (add_zero f.degree) (compose g.val f.arrow)
    have hc : P' (heads (e ⟨j,hj⟩)) := hClear (e ⟨j,hj⟩)
    have he : heads (e ⟨j,hj⟩) = nativeBlockClosedHead_asGraded31 k j := by
      simp only [heads,Equiv.symm_apply_apply]
    have hc' : P' (nativeBlockClosedHead_asGraded31 k j) := (congrArg P' he).mp hc
    obtain ⟨a,ha⟩ := hc'
    let r := j.2.atPos.q
    let b : Homogeneous j.1.val C (q+1-r) :=
      regrade (show ((q+1)+1-r)-1=q+1-r by omega) a
    refine ⟨layerIn k K (A:=A) (B:=C) n q (j.1,r) (ULift.up b ⊗ₜ[k] j.2.right),?_⟩
    unfold P
    rw [nativeClosedHeadBlockTerm_actual31]
    refine nativeZeroPostBlock_headPrimitive31 k K g.val n q (j.1,r)
      (nativeBlockActualClosedHead31 k j) j.2.right j.2.right_closed b ?_
    unfold b
    rw [nativeHeadDelta_regrade31,nativeHeadRegrade_trans31]
    exact ha
  have hsum : P (∑ j ∈ t, c j • nativeClosedHeadBlockTerm31 k K A B n j) ∈ J := by
    rw [map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smul]
    exact Submodule.smul_mem J _ (hterm j hj)
  obtain ⟨w,hw⟩ := hsum
  refine ⟨C,s,hs,w + nativeZeroPostBlock31 k K g.val (n+1) q z₀,?_⟩
  rw [map_add,hw]
  change P (∑ j ∈ t, c j • nativeClosedHeadBlockTerm31 k K A B n j) +
    internalN k K A (n+1) C q (nativeZeroPostBlock31 k K g.val (n+1) q z₀) = P z
  rw [nativeZeroPostBlock_internal31 k K g.val g.property (n+1) q z₀]
  change P (∑ j ∈ t, c j • nativeClosedHeadBlockTerm31 k K A B n j) +
    P (internalN k K A (n+1) B q z₀) = P z
  rw [← map_add,hz₀]

#print axioms nativeBlockActualClosedHead_closed31
#print axioms nativeClosedHeadBlockTerm_actual31
#print axioms nativeClosedHeadBlock_postBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
