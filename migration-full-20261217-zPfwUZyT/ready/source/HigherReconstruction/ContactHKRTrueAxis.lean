import HigherReconstruction.ContactHKREulerNormalized
import HigherReconstruction.ContactHKRExteriorContraction
import HigherReconstruction.ContactHKREvenShuffle
import HigherReconstruction.ContactHKRCoordinateProducts

/-! Actual normalized coordinate operators on both kinds of even
generator. Exterior derivatives return the scalar unit; the logarithmic
period derivative returns u, not 1. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar

variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def thetaDiff (i : I) : Exterior k I →ₗ[k] Exterior k I :=
  (ExteriorDiff.contract (LinearMap.proj (R:=Periodic k) (φ:=fun _ : I => Periodic k) i)).restrictScalars k

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem thetaDiff_scalar (i : I) (r : Periodic k) :
    thetaDiff (k:=k) i (algebraMap (Periodic k) (Exterior k I) r) = 0 :=
  ExteriorDiff.contract_scalar _ _

omit [CharZero k] [Fintype I] in
theorem thetaDiff_axis (i j : I) :
    thetaDiff (k:=k) i (theta k j) = if i = j then 1 else 0 := by
  change ExteriorDiff.contract (R:=Periodic k) (V:=I → Periodic k)
    (LinearMap.proj (R:=Periodic k) (φ:=fun _ : I => Periodic k) i)
    (ExteriorAlgebra.ι (Periodic k) (Pi.single j 1 : I → Periodic k)) = _
  rw [ExteriorDiff.contract_ι]
  by_cases h : i = j
  · subst i
    simp
  · rw [if_neg h]
    simp [Pi.single_eq_of_ne h]

def reducedTheta (i : I) : Aug k (Exterior k I) →ₗ[k] Exterior k I :=
  (scalars k (Exterior k I)).liftQ (thetaDiff i) (by
    rw [HigherReconstruction.ContactFormal.NormalizedBar.scalars,Submodule.span_le]
    intro x h
    have E : x = 1 := Set.mem_singleton_iff.mp h
    subst x
    simpa only [map_one] using thetaDiff_scalar (k:=k) i 1)

omit [CharZero k] [Fintype I] [DecidableEq I] in
theorem reducedTheta_norm (i : I) (x : Exterior k I) :
    reducedTheta (k:=k) i (norm x) = thetaDiff i x := rfl

theorem theta_support_exp_zero (i : I) (z : P.S × ℤ)
    (hz : z ∈ (P.basic.repr (theta k i)).support) : z.2 = 0 := by
  let T := P.evenFrame
  have h : theta k i ∈ (evenLayers k I).slice 1 := letter_exact i
  have sz : T.e z = 1 := by
    by_contra ne
    apply Finsupp.mem_support_iff.mp hz
    change T.basis.coord z (theta k i) = 0
    rw [← T.coord z,LinearMap.comp_apply,Layers.project_slice _ _ h,if_neg (Ne.symm ne),map_zero]
  have g := T.support (theta_one i) z hz
  change wt false P.g z + 1 = 1 at g
  change P.size z.1 = 1 at sz
  simp only [wt,Palette.g,step] at g
  omega

theorem euler_theta (i : I) : euler P (theta k i) = 0 := by
  apply P.basic.repr.injective
  rw [map_zero,euler_repr]
  ext z
  rw [expWeight_apply,Finsupp.zero_apply]
  by_cases h : z ∈ (P.basic.repr (theta k i)).support
  · rw [theta_support_exp_zero P i z h,Int.cast_zero,zero_mul]
  · rw [Finsupp.notMem_support_iff.mp h,mul_zero]

def trueRead : Option I → Aug k (Exterior k I) →ₗ[k] Exterior k I
  | none => reducedEuler P
  | some i => reducedTheta i

def axisValue : Option I → Exterior k I
  | none => axis k none
  | some _ => 1

theorem true_value (c d : Option I) :
    trueRead P c (norm (axis k d)) = if c = d then axisValue c else 0 := by
  cases c <;> cases d
  · simp only [trueRead,reducedEuler_norm,axisValue,if_true,axis]
    rw [Algebra.algebraMap_eq_smul_one,euler_on_period,Int.cast_one,one_smul]
  · simp [trueRead,reducedEuler_norm,axis,euler_theta]
  · simp [trueRead,reducedTheta_norm,axis,thetaDiff_scalar]
  · simp [trueRead,reducedTheta_norm,axis,axisValue,thetaDiff_axis]

theorem true_axis_pair {n : ℕ} (labels word : Fin n → Option I) :
    orderedCoordinate (trueRead P) word (divided word (axis k)) = diagonalValue (axisValue (k:=k)) word ∧
    ((∀ σ : Equiv.Perm (Fin n), word ≠ labels ∘ σ) →
       orderedCoordinate (trueRead P) word (divided labels (axis k)) = 0) :=
  ⟨ordered_divided_self _ _ _ _ (true_value P),
   ordered_divided_other _ _ _ _ _ (true_value P)⟩

#print axioms thetaDiff_axis
#print axioms euler_theta
#print axioms true_axis_pair
end HigherReconstruction.ContactFormal.HKR
