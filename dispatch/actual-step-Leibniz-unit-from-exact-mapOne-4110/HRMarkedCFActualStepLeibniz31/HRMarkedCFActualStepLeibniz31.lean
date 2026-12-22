import HigherReconstruction.HHAngularCFDerivatives
import HigherReconstruction.HHAngularAxisSigns
import HigherReconstruction.ContactHKREulerLeibniz

/-! The actual Cattaneo–Felder target step satisfies the signed product
rule on the original ordered exterior–Laurent algebra. In particular the
period derivative is even and an exterior contraction crosses the actual
Clifford involution, not a sign parameter supplied to a replacement map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.FormalDiagonalHessian (Periodic)
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

def cfActualStepParity31 (r : Option I) (x : Exterior k I) : Exterior k I :=
  match r with
  | none => x
  | some _ => grade x

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem cfActualStepParity_one31 (r : Option I) :
    cfActualStepParity31 r (1 : Exterior k I) = 1 := by
  cases r with
  | none => rfl
  | some j =>
    let σ := KoszulWick.sign (R:=Periodic k) (V:=I → Periodic k)
    change σ 1 = 1
    exact map_one σ

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem cfActualStepParity_mul31 (r : Option I) (x y : Exterior k I) :
    cfActualStepParity31 r (x*y) =
      cfActualStepParity31 r x * cfActualStepParity31 r y := by
  cases r with
  | none => rfl
  | some j =>
    let σ := KoszulWick.sign (R:=Periodic k) (V:=I → Periodic k)
    change σ (x*y) = σ x * σ y
    exact map_mul σ x y

theorem cfActualStep_unit31 (P : Palette k I) (r : Option I) :
    stepAt P r 1 = 0 := label_unit P (flag r)

theorem cfActualStep_leibniz31 (P : Palette k I) (r : Option I)
    (x y : Exterior k I) :
    stepAt P r (x*y) =
      stepAt P r x*y + cfActualStepParity31 r x * stepAt P r y := by
  cases r with
  | none =>
    have h : stepAt P (none : Option I) = du P := by
      simp only [stepAt,flag,Label.hit,Hit.act,pow_one]
    simp only [h,cfActualStepParity31,du_apply,euler_mul,smul_add,
      smul_mul_assoc,mul_smul_comm]
  | some i =>
    let f := LinearMap.proj (R:=Periodic k) (φ:=fun _ : I => Periodic k) i
    let σ := KoszulWick.sign (R:=Periodic k) (V:=I → Periodic k)
    change KoszulWick.c f (x*y) = KoszulWick.c f x*y + σ x * KoszulWick.c f y
    exact KoszulWick.c_mul f x y

#print axioms cfActualStepParity_one31
#print axioms cfActualStepParity_mul31
#print axioms cfActualStep_unit31
#print axioms cfActualStep_leibniz31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.OrderingSign
