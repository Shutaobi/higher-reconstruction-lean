import D5GeoKMUniversalFirstActualVCutEquiv
import D5GeoKMUniversalResidualAmbientGeneration

/-! On the actual D(B) the original v wire is exactly the first graph
equation together with F. On each genuine full pivot no equations are
lost by restricting to the original B P_v-open. The proof uses the
original B witness and the exact universal pivot elimination, not a
domain claim for the later completed base or a smooth-fibre substitute. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev FirstVOriginalBOpen := Localization.Away (firstUProdB K)
def firstVOriginalBRead : FirstUProduct K →+* FirstVOriginalBOpen K := algebraMap _ _
def firstVOriginalBInv : FirstVOriginalBOpen K :=
  IsLocalization.Away.invSelf (S := FirstVOriginalBOpen K) (firstUProdB K)

private theorem firstVOriginalB_mul_inv :
    firstVOriginalBRead K (firstUProdB K) * firstVOriginalBInv K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstVOriginalBOpen K) (firstUProdB K)

def firstVWireOnB : Ideal (FirstVOriginalBOpen K) :=
  Ideal.span ({firstVOriginalBRead K (firstVProdWireA K), firstVOriginalBRead K (firstVProdWireD K)}
    : Set (FirstVOriginalBOpen K))

def firstVGraphOnB : Ideal (FirstVOriginalBOpen K) :=
  Ideal.span ({firstVOriginalBRead K (firstVProdWireA K), firstVOriginalBRead K (firstUProdF K)}
    : Set (FirstVOriginalBOpen K))

theorem firstVOriginalB_wire_eq_graph :
    firstVWireOnB K = firstVGraphOnB K := by
  let f := firstVOriginalBRead K
  let a := f (firstVProdWireA K)
  let c := f (firstUProdC K)
  let b := f (firstUProdB K)
  let d := f (firstVProdWireD K)
  let F := f (firstUProdF K)
  let bi := firstVOriginalBInv K
  have hk : F = a * c + b * d := by
    have h := congrArg f (firstVProd_wire_expansion K)
    simpa only [map_mul, map_add] using h
  have hb : b * bi = 1 := firstVOriginalB_mul_inv K
  have hd : d = bi * (F - a * c) := by
    rw [hk, add_comm (a * c) (b * d), add_sub_cancel_right]
    calc
      _ = (b * bi) * d := by rw [hb, one_mul]
      _ = _ := by ring
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      exact Ideal.subset_span (by simp)
    · have hz' : z = d := Set.mem_singleton_iff.mp h
      subst z
      have hF : F ∈ firstVGraphOnB K := Ideal.subset_span (by simp)
      have hA : a ∈ firstVGraphOnB K := Ideal.subset_span (by simp)
      rw [hd]
      exact (firstVGraphOnB K).mul_mem_left bi
        ((firstVGraphOnB K).sub_mem hF ((firstVGraphOnB K).mul_mem_right c hA))
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      exact Ideal.subset_span (by simp)
    · have hz' : z = F := Set.mem_singleton_iff.mp h
      subst z
      have hD : d ∈ firstVWireOnB K := Ideal.subset_span (by simp)
      have hA : a ∈ firstVWireOnB K := Ideal.subset_span (by simp)
      rw [hk]
      exact (firstVWireOnB K).add_mem ((firstVWireOnB K).mul_mem_right c hA)
        ((firstVWireOnB K).mul_mem_left b hD)

local instance firstVPivotRing (r : Fin 5) : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)
local instance firstVPivotModule (r : Fin 5) : Module (EAt K r) (EAt K r) :=
  @Semiring.toModule (EAt K r) (Ideal.Quotient.semiring (pivotAtIdeal K r))
local instance firstVPivotAction (r : Fin 5) : DistribMulAction (EAt K r) (EAt K r) :=
  (firstVPivotModule K r).toDistribMulAction

def firstVPivotDenseDen (r : Fin 5) : EAt K r :=
  oldToResidual K r (originalOldVB K) * eAtCoeff K r (vProduct K)

abbrev FirstVPivotBPv (r : Fin 5) := Localization.Away (firstVPivotDenseDen K r)
def firstVPivotBPvRead (r : Fin 5) : EAt K r →+* FirstVPivotBPv K r := algebraMap _ _

theorem firstVPivot_denseDen_ne_zero (r : Fin 5) : firstVPivotDenseDen K r ≠ 0 := by
  letI : IsDomain (EAt K r) := (universal_residual_eliminate_U K r).toMulEquiv.isDomain (EFree K)
  exact mul_ne_zero (originalPivot_B_ne_zero K r) (universal_residual_vProduct_ne_zero K r)

theorem firstVPivotBPvRead_injective (r : Fin 5) : Function.Injective (firstVPivotBPvRead K r) := by
  letI : IsDomain (EAt K r) := (universal_residual_eliminate_U K r).toMulEquiv.isDomain (EFree K)
  have h : Submonoid.powers (firstVPivotDenseDen K r) ≤ nonZeroDivisors (EAt K r) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (firstVPivot_denseDen_ne_zero K r))
  exact IsLocalization.injective (S := FirstVPivotBPv K r) h

#print axioms firstVOriginalB_wire_eq_graph
#print axioms firstVPivot_denseDen_ne_zero
#print axioms firstVPivotBPvRead_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
