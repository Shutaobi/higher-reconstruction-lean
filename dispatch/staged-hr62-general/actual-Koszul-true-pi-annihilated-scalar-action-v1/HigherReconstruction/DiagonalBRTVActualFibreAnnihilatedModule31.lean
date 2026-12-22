import HigherReconstruction.DiagonalBRTVQuotient

/-! Transport an actual P-module killed by the original F to an
R-module along the same surjective π. The operation uses a lift of a
scalar but its value is proved independent using the exact kernel
of π. The original P-action is read back on every actual π(p). -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)

def nativeFibreScalarLift31 (r : R) : P k I := Classical.choose (s.onto r)

theorem nativeFibreScalarLift_pi31 (r : R) : s.π (nativeFibreScalarLift31 s r) = r :=
  Classical.choose_spec (s.onto r)

variable {M : Type u} [AddCommGroup M] [Module (P k I) M]
variable (hF : ∀ x : M, F • x = 0)

include hF in
theorem nativeFibreSmul_independent31 {a b : P k I} (h : s.π a = s.π b) (x : M) :
    a • x = b • x := by
  have hd : s.π (a-b) = 0 := by rw [map_sub,h,sub_self]
  have hm : a-b ∈ Ideal.span ({F} : Set (P k I)) := (s.eq_zero _).mp hd
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hm
  have hz : (a-b) • x = 0 := by rw [hc,mul_comm F c,mul_smul,hF,smul_zero]
  exact sub_eq_zero.mp ((sub_smul a b x).symm.trans hz)

def nativeFibreAnnihilatedModule31 : Module R M where
  smul := fun r x => nativeFibreScalarLift31 s r • x
  one_smul x := by
    change nativeFibreScalarLift31 s 1 • x = x
    exact (nativeFibreSmul_independent31 s hF
      ((nativeFibreScalarLift_pi31 s 1).trans (s.π.map_one).symm) x).trans (one_smul _ _)
  mul_smul r t x := by
    change nativeFibreScalarLift31 s (r*t) • x =
      nativeFibreScalarLift31 s r • (nativeFibreScalarLift31 s t • x)
    have h : s.π (nativeFibreScalarLift31 s (r*t)) =
        s.π (nativeFibreScalarLift31 s r * nativeFibreScalarLift31 s t) := by
      rw [map_mul,nativeFibreScalarLift_pi31,nativeFibreScalarLift_pi31,nativeFibreScalarLift_pi31]
    exact (nativeFibreSmul_independent31 s hF h x).trans (mul_smul _ _ _)
  smul_zero r := by
    change nativeFibreScalarLift31 s r • (0 : M) = 0
    exact smul_zero _
  smul_add r x y := by
    change nativeFibreScalarLift31 s r • (x+y) =
      nativeFibreScalarLift31 s r • x + nativeFibreScalarLift31 s r • y
    exact smul_add _ _ _
  add_smul r t x := by
    change nativeFibreScalarLift31 s (r+t) • x =
      nativeFibreScalarLift31 s r • x + nativeFibreScalarLift31 s t • x
    have h : s.π (nativeFibreScalarLift31 s (r+t)) =
        s.π (nativeFibreScalarLift31 s r + nativeFibreScalarLift31 s t) := by
      rw [map_add,nativeFibreScalarLift_pi31,nativeFibreScalarLift_pi31,nativeFibreScalarLift_pi31]
    exact (nativeFibreSmul_independent31 s hF h x).trans (add_smul _ _ _)
  zero_smul x := by
    change nativeFibreScalarLift31 s 0 • x = 0
    exact (nativeFibreSmul_independent31 s hF
      ((nativeFibreScalarLift_pi31 s 0).trans (s.π.map_zero).symm) x).trans (zero_smul _ _)

theorem nativeFibreAnnihilatedModule_pi_smul31 (p : P k I) (x : M) :
    letI := nativeFibreAnnihilatedModule31 s hF
    s.π p • x = p • x :=
  nativeFibreSmul_independent31 s hF (nativeFibreScalarLift_pi31 s (s.π p)) x

#print axioms nativeFibreSmul_independent31
#print axioms nativeFibreAnnihilatedModule31
#print axioms nativeFibreAnnihilatedModule_pi_smul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
