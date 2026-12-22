import HigherReconstruction.DiagonalSection31CFOriginalA5S2InternalGroundGapResidual31
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Arbitrarily many actual internal ground points in the native S₂
collar. Read their precise labels through the original Index.split.
This is the derivative of the original blow-down, not a derivative
of a replacement cube or a claim about the boundary normal sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index

variable {b m s l : ℕ}

theorem cf31OriginalA5MixedGroundBlock_read31
    (C : Index m s l) (x : Chart ℝ b (l+1)) (ρ : ℝ) (u : Fin s → ℝ) (q : ℝ) :
    let X := C.chart ρ u (Function.update x (.inr C.mark) q)
    (aerial X moving, fun j : Fin s => X (.inr (C.split.symm (.inl j)))) =
      ((q,ρ),fun j : Fin s => q + ρ*u j) := by
  intro X
  apply Prod.ext
  · have h := C.moving_point ρ u (Function.update x (.inr C.mark) q)
    simpa only [X,Function.update_self] using h
  · funext j
    change (C.chart ρ u (Function.update x (.inr C.mark) q)) (.inr (C.split.symm (.inl j))) =
      q+ρ*u j
    simp only [chart,Equiv.apply_symm_apply,Sum.elim_inl,Function.update_self]

theorem cf31OriginalA5MixedGroundBlock_derivative31
    (C : Index m s l) (x : Chart ℝ b (l+1)) (ρ : ℝ) (u : Fin s → ℝ) (q : ℝ) :
    let F : ℝ × (Fin s → ℝ) × ℝ → (ℝ × ℝ) × (Fin s → ℝ) := fun p =>
      let X := C.chart p.1 p.2.1 (Function.update x (.inr C.mark) p.2.2)
      (aerial X moving, fun j : Fin s => X (.inr (C.split.symm (.inl j))))
    ∀ h : ℝ × (Fin s → ℝ) × ℝ, fderiv ℝ F (ρ,u,q) h =
      ((h.2.2,h.1),fun j : Fin s => h.2.2 + (ρ * h.2.1 j + u j * h.1)) := by
  intro F h
  let V := Fin s → ℝ
  let P : ℝ × V × ℝ := (ρ,u,q)
  let dρ := ContinuousLinearMap.fst ℝ ℝ (V × ℝ)
  let du := (ContinuousLinearMap.fst ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (V × ℝ))
  let dq := (ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (V × ℝ))
  have hρ : HasFDerivAt (fun p : ℝ × V × ℝ => p.1) dρ P := hasFDerivAt_fst
  have hd : HasFDerivAt (fun p : ℝ × V × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ (V × ℝ)) P := hasFDerivAt_snd
  have hu : HasFDerivAt (fun p : ℝ × V × ℝ => p.2.1) du P := hd.fst
  have hq : HasFDerivAt (fun p : ℝ × V × ℝ => p.2.2) dq P := hd.snd
  let d (j : Fin s) : (ℝ × V × ℝ) →L[ℝ] ℝ :=
    dq + ρ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin s => ℝ) j).comp du +
      u j • dρ
  have hf (j : Fin s) : HasFDerivAt (fun p : ℝ × V × ℝ => p.2.2+p.1*p.2.1 j) (d j) P := by
    have H := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin s => ℝ) j).hasFDerivAt.comp P hu
    have T := hq.add (hρ.fun_mul H)
    have e : dq + (ρ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin s => ℝ) j).comp du +
         u j • dρ) = d j := (add_assoc _ _ _).symm
    have T' : HasFDerivAt (fun p : ℝ × V × ℝ => p.2.2 + p.1 * p.2.1 j)
        (dq + (ρ • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin s => ℝ) j).comp du +
          u j • dρ)) P := T
    exact e ▸ T'
  let dw := ContinuousLinearMap.pi d
  have hW : HasFDerivAt (fun p : ℝ × V × ℝ => fun j : Fin s => p.2.2+p.1*p.2.1 j) dw P :=
    hasFDerivAt_pi'.mpr hf
  have e : F = fun p : ℝ × V × ℝ => ((p.2.2,p.1),fun j : Fin s => p.2.2+p.1*p.2.1 j) := by
    funext p
    exact cf31OriginalA5MixedGroundBlock_read31 C x p.1 p.2.1 p.2.2
  have E : fderiv ℝ F P = (dq.prod dρ).prod dw :=
    (congrArg (fun f : ℝ × V × ℝ → (ℝ × ℝ) × V => fderiv ℝ f P) e).trans
      ((hq.prodMk hρ).prodMk hW).fderiv
  change (fderiv ℝ F P) h = _
  rw [E]
  apply Prod.ext
  · rfl
  · funext j
    change h.2.2 + ρ * h.2.1 j + u j * h.1 =
      h.2.2 + (ρ * h.2.1 j + u j * h.1)
    exact add_assoc _ _ _

#print axioms cf31OriginalA5MixedGroundBlock_read31
#print axioms cf31OriginalA5MixedGroundBlock_derivative31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index
end
