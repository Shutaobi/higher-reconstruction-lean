import HigherReconstruction.DiagonalBRTVNativeBoundedHomotopy
import HigherReconstruction.DiagonalBRTVNativePerfectIntegralShift31
import HigherReconstruction.DiagonalBRTVNativeChainConeShiftGrade31

/-! Every actual integral cochain shift respects the original native
homotopy relation. The homotopy in degree i uses the original row
H_(i+r), the literal index transport, and the same degree sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

private theorem actualNativeIntegralHomotopy_rowCast31 {A B : BoundedCoh R}
    (H : ∀ i : ℤ, A.cochain.X (i+1) →ₗ[R] B.cochain.X i)
    {i j : ℤ} (e : i = j) (x : A.cochain.X (i+1)) :
    H j (castComponent A (congrArg (fun n : ℤ => n+1) e) x) =
      castComponent B e (H i x) := by
  cases e
  rfl

theorem actualNativeHomotopy_integralShift31 {A B : BoundedCoh R}
    (f g : A ⟶ B) (r : ℤ) (h : homotopyRel R f g) :
    homotopyRel R ((nativeShiftBoundedFunctor31 R r).map f)
      ((nativeShiftBoundedFunctor31 R r).map g) := by
  obtain ⟨H,hH⟩ := h
  let F : Chain A.cochain B.cochain := f
  let G : Chain A.cochain B.cochain := g
  let sr : R := degreeSign R r
  have hs : sr * sr = 1 := actualNativeConeShift_sign_sq31 r
  refine ⟨fun i => sr • (H (i+r)).comp (castComponent A (actualNativeConeShiftIndex31 i r).symm),?_⟩
  intro i x
  let e := actualNativeConeShiftIndex31 i r
  let e' := actualNativeConeShiftIndex31 (i+1) r
  let x₀ : A.cochain.X ((i+r)+1) := castComponent A e.symm x
  have hx : castComponent A e x₀ = x :=
    (castComponent_trans A e.symm e x).trans (actualNativeConeShift_cast_loop31 A _ x)
  have hFirst : (nativeShift31 B r).cochain.d i (sr • H (i+r) x₀) =
      castComponent B e (B.cochain.d (i+r) (H (i+r) x₀)) := by
    calc
      _ = sr • castComponent B e (B.cochain.d (i+r) (sr • H (i+r) x₀)) :=
        actualNativeConeShift_shift_d31 B r i _
      _ = _ := by simp only [map_smul, smul_smul, hs, one_smul]
  have hCastD : castComponent A e'.symm ((nativeShift31 A r).cochain.d (i+1) x) =
      sr • A.cochain.d ((i+1)+r) x := by
    have hd := congrArg (castComponent A e'.symm) (actualNativeConeShift_shift_d31 A r (i+1) x)
    simpa only [map_smul, castComponent_trans, actualNativeConeShift_cast_loop31] using hd
  have hSecondStep : sr • H ((i+1)+r) (castComponent A e'.symm ((nativeShift31 A r).cochain.d (i+1) x)) =
      H ((i+1)+r) (A.cochain.d ((i+1)+r) x) := by
    rw [hCastD, map_smul, smul_smul, hs, one_smul]
  have hSecond : H ((i+1)+r) (A.cochain.d ((i+1)+r) x) =
      castComponent B e (H ((i+r)+1) (A.cochain.d ((i+r)+1) x₀)) := by
    rw [← hx, castComponent_d]
    exact actualNativeIntegralHomotopy_rowCast31 H e _
  have hLeft : F.app ((i+1)+r) x - G.app ((i+1)+r) x =
      castComponent B e (F.app ((i+r)+1) x₀ - G.app ((i+r)+1) x₀) := by
    rw [← hx, actualNativeConeShift_chain_cast31 F e x₀,
      actualNativeConeShift_chain_cast31 G e x₀, map_sub]
  change F.app ((i+1)+r) x - G.app ((i+1)+r) x =
    @Add.add (B.cochain.X ((i+1)+r)) _
      ((nativeShift31 B r).cochain.d i (sr • H (i+r) x₀))
      (sr • H ((i+1)+r) (castComponent A e'.symm ((nativeShift31 A r).cochain.d (i+1) x)))
  calc
    _ = castComponent B e (F.app ((i+r)+1) x₀ - G.app ((i+r)+1) x₀) := hLeft
    _ = castComponent B e (B.cochain.d (i+r) (H (i+r) x₀) +
        H ((i+r)+1) (A.cochain.d ((i+r)+1) x₀)) := congrArg (castComponent B e) (hH (i+r) x₀)
    _ = castComponent B e (B.cochain.d (i+r) (H (i+r) x₀)) +
        castComponent B e (H ((i+r)+1) (A.cochain.d ((i+r)+1) x₀)) := map_add _ _ _
    _ = _ := congrArg₂ (fun a b : B.cochain.X ((i+1)+r) => a + b)
      hFirst.symm (hSecond.symm.trans hSecondStep.symm)

#print axioms actualNativeHomotopy_integralShift31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
