import HigherReconstruction.DiagonalBRTVActualKoszulGradedHom31

/-! Actual composability of all-degree K-linear maps, in the original
native order with the original sign. No chosen cycle representatives
or degree-zero replacement occur in this argument. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B C : KoszulBounded31 F}
set_option maxRecDepth 4700

theorem actualKoszulCohsHom_comp31 {p q : ℤ}
    {f : Homogeneous A.base B.base p} {g : Homogeneous B.base C.base q}
    (hf : f ∈ actualKoszulCohsHom31 A B p) (hg : g ∈ actualKoszulCohsHom31 B C q) :
    compose g f ∈ actualKoszulCohsHom31 A C (p+q) := by
  rw [actualKoszulCohsHom_mem31] at hf hg ⊢
  let L : Homogeneous A.base C.base ((p+q)+(-1)) :=
    regrade (show (-1)+(p+q)=(p+q)+(-1) by omega) (compose (compose g f) A.action.h)
  let M : Homogeneous A.base C.base ((p+q)+(-1)) :=
    regrade (show p+((-1)+q)=(p+q)+(-1) by omega) (compose (compose g B.action.h) f)
  let R : Homogeneous A.base C.base ((p+q)+(-1)) :=
    regrade (show p+(q+(-1))=(p+q)+(-1) by omega) (compose (compose C.action.h g) f)
  have h₁ := congrArg (fun u : Homogeneous A.base B.base (p+(-1)) =>
    regrade (show (p+(-1))+q=(p+q)+(-1) by omega) (compose g u)) hf
  simp only [actualRegrade_comp_inner31,BoundedCoh.comp_smul_right,compose_assoc,
    actualRegrade_trans31,actualRegrade_smul31] at h₁
  have hL : L = degreeSign (P k I) p • M := h₁
  have h₂ := congrArg (fun u : Homogeneous B.base C.base (q+(-1)) =>
    regrade (show p+(q+(-1))=(p+q)+(-1) by omega) (compose u f)) hg
  simp only [actualRegrade_comp_outer31,BoundedCoh.comp_smul_left,actualRegrade_trans31,actualRegrade_smul31] at h₂
  have hM : M = degreeSign (P k I) q • R := h₂
  have hR : L = degreeSign (P k I) p • (degreeSign (P k I) q • R) :=
    hL.trans (congrArg (fun u => degreeSign (P k I) p • u) hM)
  change L = degreeSign (P k I) (p+q) • compose C.action.h (compose g f)
  rw [compose_assoc,degreeSign_add]
  change L = (degreeSign (P k I) q * degreeSign (P k I) p) • R
  rw [mul_comm,← smul_smul]
  exact hR

theorem actualKoszulCohsHom_id31 (A : KoszulBounded31 F) :
    idHom A.base ∈ actualKoszulCohsHom31 A A 0 := by
  rw [actualKoszulCohsHom_mem31]
  rw [BoundedCoh.comp_id_left,BoundedCoh.comp_id_right,actualRegrade_trans31]
  simp only [actualRegrade_self31,show degreeSign (P k I) 0 = 1 by simp [degreeSign],one_smul]

def actualKoszulCohsComp31 {p q : ℤ}
    (g : actualKoszulCohsHom31 B C q) (f : actualKoszulCohsHom31 A B p) :
    actualKoszulCohsHom31 A C (p+q) :=
  ⟨compose g.val f.val,actualKoszulCohsHom_comp31 f.property g.property⟩

#print axioms actualKoszulCohsHom_comp31
#print axioms actualKoszulCohsHom_id31
#print axioms actualKoszulCohsComp31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
