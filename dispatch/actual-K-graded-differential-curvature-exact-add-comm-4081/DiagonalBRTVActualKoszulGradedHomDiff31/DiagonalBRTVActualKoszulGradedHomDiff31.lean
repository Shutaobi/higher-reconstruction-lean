import HigherReconstruction.DiagonalBRTVActualKoszulGradedHom31

/-! The very native differential preserves the all-degree K-linear
maps. The two curvature contributions are the same literal
F scalar from the two h commutators and cancel. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
open DiagonalTower (Cochain)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}
set_option maxRecDepth 4700

theorem actualKoszulCohsHom_delta31 {q : ℤ} {f : Homogeneous A.base B.base q}
    (hf : f ∈ actualKoszulCohsHom31 A B q) :
    delta q f ∈ actualKoszulCohsHom31 A B (q+1) := by
  rw [actualKoszulCohsHom_mem31] at hf ⊢
  let e : (q+(-1))+1=(q+1)+(-1) := by omega
  let Y : Homogeneous A.base B.base ((q+1)+(-1)) := regrade (show q=(q+1)+(-1) by omega) f
  let L : Homogeneous A.base B.base ((q+1)+(-1)) :=
    regrade (show (-1)+(q+1)=(q+1)+(-1) by omega) (compose (delta q f) A.action.h)
  let Z : Homogeneous A.base B.base ((q+1)+(-1)) := compose B.action.h (delta q f)
  have h₀ := congrArg (fun v : Homogeneous A.base B.base (q+(-1)) => regrade e (delta (q+(-1)) v)) hf
  have hs :
      delta (q+(-1)) (degreeSign (P k I) q • compose B.action.h f) =
        degreeSign (P k I) q • delta (q+(-1)) (compose B.action.h f) :=
    (differential (A:=A.base) (B:=B.base) (q+(-1))).map_smul _ _
  change regrade e (delta (q+(-1))
      (regrade (show (-1)+q=q+(-1) by omega) (compose f A.action.h))) =
    regrade e (delta (q+(-1)) (degreeSign (P k I) q • compose B.action.h f)) at h₀
  rw [hs] at h₀
  simp only [actualRegrade_delta31,delta_compose,actualRegrade_add31,actualRegrade_smul31,
    actualRegrade_trans31,A.action.dh,B.action.dh,BoundedCoh.comp_smul_left,BoundedCoh.comp_smul_right,BoundedCoh.comp_id_left,
    BoundedCoh.comp_id_right,actualRegrade_self31] at h₀
  have h₁ : L + degreeSign (P k I) q • (F • Y) =
      degreeSign (P k I) q • (F • Y + degreeSign (P k I) (-1) • Z) := h₀
  have hz : degreeSign (P k I) (-1) = -1 := by simp [degreeSign]
  have h₂ : L + degreeSign (P k I) q • (F • Y) =
      (-(degreeSign (P k I) q)) • Z + degreeSign (P k I) q • (F • Y) := by
    calc
      _ = _ := h₁
      _ = _ := by
        rw [hz,smul_add,smul_smul (degreeSign (P k I) q) (-1) Z,mul_neg,mul_one]
        exact add_comm (degreeSign (P k I) q • (F • Y)) ((-(degreeSign (P k I) q)) • Z)
  change L = degreeSign (P k I) (q+1) • Z
  rw [degreeSign_succ]
  exact add_right_cancel h₂

def actualKoszulCohsHomComplex31 (A B : KoszulBounded31 F) : Cochain.{u,u} (P k I) where
  X q := actualKoszulCohsHom31 A B q
  d q := ((differential (A:=A.base) (B:=B.base) q).comp
    (actualKoszulCohsHom31 A B q).subtype).codRestrict (actualKoszulCohsHom31 A B (q+1))
      (fun x => actualKoszulCohsHom_delta31 x.property)
  dd q x := Subtype.ext (delta_square q x.val)

theorem actualKoszulCohsHomComplex_d_read31 (A B : KoszulBounded31 F) (q : ℤ)
    (x : (actualKoszulCohsHomComplex31 A B).X q) :
    ((actualKoszulCohsHomComplex31 A B).d q x).val = delta q x.val := rfl

#print axioms actualKoszulCohsHom_delta31
#print axioms actualKoszulCohsHomComplex31
#print axioms actualKoszulCohsHomComplex_d_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
