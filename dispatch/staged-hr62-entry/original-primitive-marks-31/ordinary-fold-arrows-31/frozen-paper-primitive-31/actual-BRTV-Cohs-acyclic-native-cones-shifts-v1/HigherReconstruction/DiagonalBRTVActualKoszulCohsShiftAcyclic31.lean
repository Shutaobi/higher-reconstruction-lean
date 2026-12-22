import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31

/-! Acyclicity in the first dg quotient is stable under the original signed bounded K shift, without asserting K-linear contractibility of acyclic objects. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}

private theorem cohsShiftCast_inj31 (A : BoundedCoh (P k I)) {i j : ℤ} (e : i=j) :
    Function.Injective (castComponent A e) := by
  cases e
  intro x y h
  exact h

theorem actualKoszulCohsShift_acyclic31 (A : KoszulBounded31 F) (n : ℤ)
    (h : Acyclic A.base.cochain) : Acyclic (A.nativeKoszulShift31 n).base.cochain := by
  intro i x hx
  let e : (i+n)+1 = (i+1)+n := by omega
  let g : ((i+1)+n)+1 = (i+1+1)+n := by omega
  let s := degreeSign (P k I) n
  have hs : s*s=1 := by
    by_cases hn : n % 2 = 0
    · simp [s,degreeSign,hn]
    · simp [s,degreeSign,hn]
  change s • castComponent A.base g (A.base.cochain.d ((i+1)+n) x) = 0 at hx
  have hx' : castComponent A.base g (A.base.cochain.d ((i+1)+n) x) = 0 := by
    calc
      _ = s • (s • castComponent A.base g (A.base.cochain.d ((i+1)+n) x)) := by
        rw [smul_smul,hs,one_smul]
      _ = 0 := by rw [hx,smul_zero]
  have hd : A.base.cochain.d ((i+1)+n) x = 0 :=
    cohsShiftCast_inj31 A.base g (hx'.trans ((castComponent A.base g).map_zero).symm)
  let y : A.base.cochain.X ((i+n)+1) := castComponent A.base e.symm x
  have hy : A.base.cochain.d ((i+n)+1) y = 0 := by
    change A.base.cochain.d ((i+n)+1) (castComponent A.base e.symm x) = 0
    rw [castComponent_d,hd,map_zero]
  obtain ⟨z,hz⟩ := h (i+n) y hy
  refine ⟨s • z,?_⟩
  change s • castComponent A.base e (A.base.cochain.d (i+n) (s • z)) = x
  rw [map_smul,map_smul,smul_smul,hs,one_smul,hz]
  exact castComponent_trans A.base e.symm e x

#print axioms actualKoszulCohsShift_acyclic31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
