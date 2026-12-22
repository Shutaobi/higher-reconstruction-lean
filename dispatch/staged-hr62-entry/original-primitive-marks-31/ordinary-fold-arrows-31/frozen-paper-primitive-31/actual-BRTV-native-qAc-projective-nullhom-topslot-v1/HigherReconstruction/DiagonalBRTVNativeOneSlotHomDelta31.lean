import HigherReconstruction.DiagonalBRTVBoundedHomUnit

/-! A genuine single native homogeneous component. Its delta
has only the indicated two neighboring source slots, with the
original signed differential and original output cast. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R] {P A : BoundedCoh R}

def nativeOneSlotHom31 (n j : ℤ) (v : P.cochain.X j →ₗ[R] A.cochain.X (target j n)) :
    Homogeneous P A n :=
  fun i => if e : i = j then by subst i; exact v else 0

theorem nativeOneSlotHom_at31 (n j : ℤ) (v : P.cochain.X j →ₗ[R] A.cochain.X (target j n)) :
    nativeOneSlotHom31 n j v j = v := by
  simp [nativeOneSlotHom31]

theorem nativeOneSlotHom_off31 {n j i : ℤ} (v : P.cochain.X j →ₗ[R] A.cochain.X (target j n))
    (e : i ≠ j) : nativeOneSlotHom31 n j v i = 0 := by
  simp [nativeOneSlotHom31,e]

theorem nativeOneSlotHom_delta_at31 (n j : ℤ) (v : P.cochain.X j →ₗ[R] A.cochain.X (target j n))
    (x : P.cochain.X j) :
    delta n (nativeOneSlotHom31 n j v) j x =
      castComponent A (postDegree j n) (A.cochain.d (target j n) (v x)) := by
  rw [delta_eval,nativeOneSlotHom_at31,nativeOneSlotHom_off31 v (show j+1 ≠ j by omega)]
  simp only [LinearMap.zero_apply,map_zero,smul_zero,sub_zero]

theorem nativeOneSlotHom_delta_off31 {n j i : ℤ} (v : P.cochain.X j →ₗ[R] A.cochain.X (target j n))
    (e₀ : i ≠ j) (e₁ : i+1 ≠ j) (x : P.cochain.X i) :
    delta n (nativeOneSlotHom31 n j v) i x = 0 := by
  rw [delta_eval,nativeOneSlotHom_off31 v e₀,nativeOneSlotHom_off31 v e₁]
  simp only [LinearMap.zero_apply,map_zero,smul_zero,sub_zero]

#print axioms nativeOneSlotHom_at31
#print axioms nativeOneSlotHom_off31
#print axioms nativeOneSlotHom_delta_at31
#print axioms nativeOneSlotHom_delta_off31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
