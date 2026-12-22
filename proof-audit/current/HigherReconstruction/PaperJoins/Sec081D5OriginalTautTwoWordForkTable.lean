import HigherReconstruction.GKExtended
import HigherReconstruction.D5GeoCompletedChartExtracted
import Mathlib.Tactic.Abel

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
open Moment Moment.Transfer
universe u

/-- Four literal entries of the original two-path chart certificate, pushed
through the already chosen Cech augmentation. No cyclicity, rank, change
of base, or independently chosen representation is used in this table. -/
theorem originalTautologicalForkTable22
    {K Γ E : Type u} [Field K] [Ring Γ] [Ring E]
    [Algebra (Cartan K) Γ] [Algebra (Ambient K) Γ] [Algebra (Ambient K) E]
    {b : Weyl.Vec (Cartan K)} (T : Extending.Extended b Γ)
    (i : Γ →ₐ[Ambient K] E) :
    let P := T.X .plus * T.X .qplus
    let N := T.X .minus * T.X .qminus
    let c := T.U * T.X .u₂
    let r := c * P
    i (c * T.X .v₂) =
        i ((b 1-b 2) • T.U + (-(b 0+b 1)) • T.U + T.U * T.X .v₁ * T.X .u₁) ∧
    i (r * P) = i ((-(b 3-b 4)) • r) ∧
    i (c * N) = i ((b 2-b 3) • c + (c * T.X .v₂) * T.X .u₂ - r) ∧
    i (r * N) = i ((b 2-b 3) • r + (r * T.X .v₂) * T.X .u₂ - (-(b 3-b 4)) • r) := by
  let P := T.X .plus * T.X .qplus
  let N := T.X .minus * T.X .qminus
  let c := T.U * T.X .u₂
  let r := c * P
  let l₀ := -(b 0+b 1)
  let l₂ := b 1-b 2
  let l₃ := b 2-b 3
  let lp := -(b 3-b 4)
  have rightCoeff (d : Cartan K) (a e : Γ) (h : a*e=a) :
      a*(d • e)=d • a :=
    (Algebra.mul_smul_comm d a e).trans (congrArg (fun z : Γ => d • z) h)
  have returnU : T.U*(T.Z*T.U)=l₀ • T.U := calc
    _ = (T.U*T.Z)*T.U := (mul_assoc _ _ _).symm
    _ = (l₀ • T.E none)*T.U := congrArg (fun z : Γ => z*T.U) T.extra
    _ = l₀ • (T.E none*T.U) := Algebra.smul_mul_assoc _ _ _
    _ = _ := congrArg (fun z : Γ => l₀ • z) T.sourceU
  have second : T.X .u₂*T.X .v₂ =
      l₂ • T.E (some 1) + T.Z*T.U + T.X .v₁*T.X .u₁ :=
    sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp T.second)
  have cv : c*T.X .v₂ = l₂ • T.U + l₀ • T.U + T.U*T.X .v₁*T.X .u₁ := calc
    _ = T.U*(T.X .u₂*T.X .v₂) := mul_assoc _ _ _
    _ = T.U*(l₂ • T.E (some 1) + T.Z*T.U + T.X .v₁*T.X .u₁) :=
      congrArg (fun z : Γ => T.U*z) second
    _ = _ := by
      rw [mul_add, mul_add, rightCoeff l₂ _ _ T.targetU, returnU,
        ← mul_assoc T.U (T.X .v₁) (T.X .u₁)]
  have pId : T.X .plus * T.E (some 3) = T.X .plus := T.target .plus
  have PP : P*P=lp • P := calc
    _ = (T.X .plus*(T.X .qplus*T.X .plus))*T.X .qplus := by simp only [P,mul_assoc]
    _ = (T.X .plus*(lp • T.E (some 3)))*T.X .qplus :=
      congrArg (fun z : Γ => (T.X .plus*z)*T.X .qplus) T.pos
    _ = (lp • T.X .plus)*T.X .qplus := congrArg (fun z : Γ => z*T.X .qplus)
      (rightCoeff lp _ _ pId)
    _ = _ := Algebra.smul_mul_assoc _ _ _
  have rP : r*P=lp • r := calc
    _ = c*(P*P) := mul_assoc _ _ _
    _ = c*(lp • P) := congrArg (fun z : Γ => c*z) PP
    _ = _ := Algebra.mul_smul_comm _ _ _
  have coord : P+N=l₃ • T.E (some 2)+T.X .v₂*T.X .u₂ :=
    sub_eq_iff_eq_add.mp T.fork
  have oppositeFork : N=l₃ • T.E (some 2)+T.X .v₂*T.X .u₂-P := calc
    N = (P+N)-P := by abel
    _ = _ := congrArg (fun z : Γ => z-P) coord
  have Nformula (a : Γ) (ha : a*T.E (some 2)=a) :
      a*N=l₃ • a+(a*T.X .v₂)*T.X .u₂-a*P := calc
    _ = a*(l₃ • T.E (some 2)+T.X .v₂*T.X .u₂-P) :=
      congrArg (fun z : Γ => a*z) oppositeFork
    _ = _ := by rw [mul_sub, mul_add, rightCoeff l₃ _ _ ha, ← mul_assoc a (T.X .v₂) (T.X .u₂)]
  have cId : c*T.E (some 2)=c :=
    (mul_assoc T.U (T.X .u₂) _).trans
      (congrArg (fun z : Γ => T.U*z) (T.target .u₂))
  have PId : P*T.E (some 2)=P :=
    (mul_assoc (T.X .plus) (T.X .qplus) _).trans
      (congrArg (fun z : Γ => T.X .plus*z) (T.target .qplus))
  have rId : r*T.E (some 2)=r :=
    (mul_assoc c P _).trans (congrArg (fun z : Γ => c*z) PId)
  have rN : r*N=l₃ • r+(r*T.X .v₂)*T.X .u₂-lp • r := by
    rw [Nformula r rId, rP]
  exact ⟨congrArg i cv, congrArg i rP, congrArg i (Nformula c cId), congrArg i rN⟩

#print axioms originalTautologicalForkTable22
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift.RelativeMark22
