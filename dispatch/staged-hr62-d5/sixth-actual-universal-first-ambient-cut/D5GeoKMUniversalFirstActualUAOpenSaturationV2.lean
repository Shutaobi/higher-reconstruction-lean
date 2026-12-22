import D5GeoKMUniversalFirstActualUCutEquiv
import D5GeoKMUniversalSixthActualOldANonzero

/-! On the original first ambient u=1 and the literal D(A), the cut
(B−VA,C+VD) is exactly (B−VA,F). Thus the extra incidence generator,
not assumed on the whole ambient, follows by the actual A-inverse.
The second half shows that no equations are lost when comparing the
constructed sixth cut to its own true D(A). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

abbrev FirstUOriginalAOpen := Localization.Away (firstUProdA K)
def firstUOriginalARead : FirstUProduct K →+* FirstUOriginalAOpen K := algebraMap _ _
def firstUOriginalAInv : FirstUOriginalAOpen K :=
  IsLocalization.Away.invSelf (S := FirstUOriginalAOpen K) (firstUProdA K)

theorem firstUOriginalA_mul_inv :
    firstUOriginalARead K (firstUProdA K) * firstUOriginalAInv K = 1 :=
  IsLocalization.Away.mul_invSelf (S := FirstUOriginalAOpen K) (firstUProdA K)

def firstUWireOnA : Ideal (FirstUOriginalAOpen K) :=
  Ideal.span ({firstUOriginalARead K (firstUProdWireB K), firstUOriginalARead K (firstUProdWireC K)}
    : Set (FirstUOriginalAOpen K))

def firstUGraphOnA : Ideal (FirstUOriginalAOpen K) :=
  Ideal.span ({firstUOriginalARead K (firstUProdWireB K), firstUOriginalARead K (firstUProdF K)}
    : Set (FirstUOriginalAOpen K))

theorem firstUOriginalA_wire_eq_graph :
    firstUWireOnA K = firstUGraphOnA K := by
  let f := firstUOriginalARead K
  let a := f (firstUProdA K)
  let b := f (firstUProdWireB K)
  let c := f (firstUProdWireC K)
  let d := f (firstUProdD K)
  let F := f (firstUProdF K)
  let ai := firstUOriginalAInv K
  have hk : F = a * c + b * d := by
    have h := congrArg f (firstUProd_wire_expansion K)
    simpa only [map_mul, map_add] using h
  have hi : a * ai = 1 := firstUOriginalA_mul_inv K
  have hc : c = ai * (F - b * d) := by
    rw [hk, add_sub_cancel_right]
    calc
      _ = (a * ai) * c := by rw [hi, one_mul]
      _ = _ := by ring
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      exact Ideal.subset_span (by simp)
    · have hz' : z = c := Set.mem_singleton_iff.mp h
      subst z
      have hF : F ∈ firstUGraphOnA K := Ideal.subset_span (by simp)
      have hB : b ∈ firstUGraphOnA K := Ideal.subset_span (by simp)
      rw [hc]
      exact (firstUGraphOnA K).mul_mem_left ai
        ((firstUGraphOnA K).sub_mem hF ((firstUGraphOnA K).mul_mem_right d hB))
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with h | h
    · subst z
      exact Ideal.subset_span (by simp)
    · have hz' : z = F := Set.mem_singleton_iff.mp h
      subst z
      have hC : c ∈ firstUWireOnA K := Ideal.subset_span (by simp)
      have hB : b ∈ firstUWireOnA K := Ideal.subset_span (by simp)
      rw [hk]
      exact (firstUWireOnA K).add_mem ((firstUWireOnA K).mul_mem_left a hC)
        ((firstUWireOnA K).mul_mem_right d hB)

variable [CharZero K]

abbrev OldUPrincipalA := Localization.Away (oldUPrincipalRead K (oldUA K))
def oldUPrincipalARead : OldUPrincipal K →+* OldUPrincipalA K := algebraMap _ _

theorem oldUPrincipalARead_injective : Function.Injective (oldUPrincipalARead K) := by
  intro a b h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := OldUPrincipalA K)
    (oldUPrincipalRead K (oldUA K)) h
  apply (oldUPuEliminationEquiv K).injective
  letI := oldUBasePuH_isDomain K
  have hu : oldUPuEliminationEquiv K (oldUPrincipalRead K (oldUA K)) ≠ 0 := by
    intro he
    apply oldUPrincipal_A_ne_zero K
    apply (oldUPuEliminationEquiv K).injective
    rwa [map_zero]
  have hh := congrArg (oldUPuEliminationEquiv K) hn
  simp only [map_mul, map_pow] at hh
  exact mul_left_cancel₀ (pow_ne_zero n hu) hh

abbrev firstUProductOriginalPu := Localization.Away (MvPolynomial.C (oldUPu K) : FirstUProduct K)

private def firstURawToPu : FirstUProduct K →+* OldUPrincipal K :=
  (oldUPrincipalRead K).comp (firstURawToChart K)

private theorem firstURawToPu_Pu_unit :
    IsUnit (firstURawToPu K (MvPolynomial.C (oldUPu K))) := by
  change IsUnit (oldUPrincipalRead K (firstURawToChart K (MvPolynomial.C (oldUPu K))))
  rw [firstURawToChart_C]
  exact IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))

def firstUProductPuToSixth : firstUProductOriginalPu K →+* OldUPrincipal K :=
  IsLocalization.Away.lift (S := firstUProductOriginalPu K) (g := firstURawToPu K)
    (MvPolynomial.C (oldUPu K)) (firstURawToPu_Pu_unit K)

theorem firstUSixth_actualA_kernel :
    RingHom.ker ((oldUPrincipalARead K).comp (firstUProductPuToSixth K)) =
      RingHom.ker (firstUProductPuToSixth K) := by
  ext z
  simp only [RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro hz
    apply oldUPrincipalARead_injective K
    rwa [map_zero]
  · intro hz
    rw [hz, map_zero]

#print axioms firstUOriginalA_wire_eq_graph
#print axioms oldUPrincipalARead_injective
#print axioms firstUSixth_actualA_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
