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
variable (K : Type u) [Field K]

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

private theorem firstV_same_wire_ideal_aux {R : Type u} [CommRing R]
    (a b c d e bi : R) (h : e = a * c + b * d) (hb : b * bi = 1) :
    Ideal.span ({a, d} : Set R) = Ideal.span ({a, e} : Set R) := by
  have hd : d = bi * (e - a * c) := by
    calc
      d = (b * bi) * d := by rw [hb, one_mul]
      _ = bi * (e - a * c) := by
        rw [h]
        ring
  let I : Ideal R := Ideal.span ({a, d} : Set R)
  let J : Ideal R := Ideal.span ({a, e} : Set R)
  have haI : a ∈ I := Ideal.subset_span (show a ∈ ({a, d} : Set R) by simp)
  have hdI : d ∈ I := Ideal.subset_span (show d ∈ ({a, d} : Set R) by simp)
  have haJ : a ∈ J := Ideal.subset_span (show a ∈ ({a, e} : Set R) by simp)
  have heJ : e ∈ J := Ideal.subset_span (show e ∈ ({a, e} : Set R) by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz' | hz'
    · rw [hz']
      exact haJ
    · rw [Set.mem_singleton_iff.mp hz', hd]
      exact J.mul_mem_left bi (J.sub_mem heJ (J.mul_mem_right c haJ))
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz' | hz'
    · rw [hz']
      exact haI
    · rw [Set.mem_singleton_iff.mp hz', h]
      exact I.add_mem (I.mul_mem_right c haI) (I.mul_mem_left b hdI)

theorem firstVOriginalB_wire_eq_graph :
    firstVWireOnB K = firstVGraphOnB K := by
  let f := firstVOriginalBRead K
  have hk : f (firstUProdF K) =
      f (firstVProdWireA K) * f (firstUProdC K) + f (firstUProdB K) * f (firstVProdWireD K) := by
    have h := congrArg f (firstVProd_wire_expansion K)
    simpa only [map_mul, map_add] using h
  exact firstV_same_wire_ideal_aux
    (f (firstVProdWireA K)) (f (firstUProdB K)) (f (firstUProdC K))
    (f (firstVProdWireD K)) (f (firstUProdF K)) (firstVOriginalBInv K) hk
    (firstVOriginalB_mul_inv K)

variable [CharZero K]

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
