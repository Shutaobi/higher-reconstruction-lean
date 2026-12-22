import D5ActualCentralMcKayD5InvariantOrigin
import HROriginalKMActualD5CentralDuValRing

/-! The actual central surface ring of the original target maps to
the two-variable formal ring by the binary-dihedral coordinates.
The manuscript's X,u=Y,Z are not permuted: u reads (ab)^2 and Z
reads i(a^6+b^6)/2. This leaf is the literal central ring map, not
a claim that its image has already been recognized as invariants. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C X HasSubst substAlgHom)
open HigherReconstruction.D5Contact.Formal.Geometry.CentralMcKayD5
universe u
variable (K : Type u) [Field K]

abbrev D5McKayUpperRing := MvPowerSeries Bool K

def originalD5McKayUpperVar (i : K) : Chart.Axis → D5McKayUpperRing K
  | .x => invariantX (X false) (X true) (C (1 / 2 : K))
  | .u => invariantZ (X false) (X true)
  | .z => invariantY (X false) (X true) (C i) (C (1 / 2 : K))

private theorem originalD5McKayUpperVar_hasSubst (i : K) :
    HasSubst (originalD5McKayUpperVar K i) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j
  cases j with
  | x => simp [originalD5McKayUpperVar, invariantX]
  | u => simp [originalD5McKayUpperVar, invariantZ]
  | z => simp [originalD5McKayUpperVar, invariantY]

def originalD5McKayUpperAmbient (i : K) : Chart.Ring3 K →ₐ[K] D5McKayUpperRing K :=
  substAlgHom (originalD5McKayUpperVar_hasSubst K i)

theorem originalD5McKayUpperAmbient_X (i : K) (j : Chart.Axis) :
    originalD5McKayUpperAmbient K i (X j) = originalD5McKayUpperVar K i j :=
  MvPowerSeries.substAlgHom_X (originalD5McKayUpperVar_hasSubst K i) j

variable [CharZero K]

theorem originalD5McKayUpperAmbient_relation (i : K) (hi : i ^ 2 = -1) :
    originalD5McKayUpperAmbient K i (originalD5DuValEquation K) = 0 := by
  let a : D5McKayUpperRing K := X false
  let b : D5McKayUpperRing K := X true
  let j : D5McKayUpperRing K := C i
  let h : D5McKayUpperRing K := C (1 / 2 : K)
  have hj : j ^ 2 = -1 := by
    change ((C i : D5McKayUpperRing K) ^ 2) = -1
    rw [← map_pow, hi, map_neg, map_one]
  have hhalf : (2 : K) * (1 / 2) = 1 := by norm_num
  have hn : (2 : D5McKayUpperRing K) * h = 1 := by
    have h' := congrArg (fun x : K => (C x : D5McKayUpperRing K)) hhalf
    simpa only [map_mul, map_ofNat, map_one] using h'
  simp only [originalD5DuValEquation, map_add, map_mul, map_pow, originalD5McKayUpperAmbient_X]
  change invariantX a b h ^ 2 + invariantZ a b * invariantY a b j h ^ 2 + invariantZ a b ^ 4 = 0
  rw [mul_comm (invariantZ a b) (invariantY a b j h ^ 2)]
  exact invariantCoordinates_read_H₀ a b j h hj hn

private theorem originalD5McKayUpperAmbient_ker (i : K) (hi : i ^ 2 = -1) :
    originalD5DuValIdeal K ≤ RingHom.ker (originalD5McKayUpperAmbient K i).toRingHom := by
  refine Ideal.span_le.mpr ?_
  intro f hf
  have e : f = originalD5DuValEquation K := Set.mem_singleton_iff.mp hf
  subst f
  exact RingHom.mem_ker.mpr (originalD5McKayUpperAmbient_relation K i hi)

def originalD5DuValMcKayRead (i : K) (hi : i ^ 2 = -1) :
    OriginalD5DuValRing K →+* D5McKayUpperRing K :=
  Ideal.Quotient.lift _ (originalD5McKayUpperAmbient K i).toRingHom
    (fun _ hf => RingHom.mem_ker.mp (originalD5McKayUpperAmbient_ker K i hi hf))

theorem originalD5DuValMcKayRead_X (i : K) (hi : i ^ 2 = -1) (j : Chart.Axis) :
    originalD5DuValMcKayRead K i hi (Ideal.Quotient.mk _ (X j)) =
      originalD5McKayUpperVar K i j :=
  originalD5McKayUpperAmbient_X K i j

#print axioms originalD5McKayUpperAmbient_relation
#print axioms originalD5DuValMcKayRead_X
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
