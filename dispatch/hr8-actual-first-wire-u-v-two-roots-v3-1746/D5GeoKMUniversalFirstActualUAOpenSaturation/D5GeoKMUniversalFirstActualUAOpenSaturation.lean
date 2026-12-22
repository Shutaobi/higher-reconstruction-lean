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

private theorem firstU_same_wire_ideal_aux {R : Type u} [CommRing R]
    (a b c d e ai : R) (h : e = a * c + b * d) (hi : a * ai = 1) :
    Ideal.span ({b, c} : Set R) = Ideal.span ({b, e} : Set R) := by
  have hc : c = ai * (e - b * d) := by
    calc
      c = (a * ai) * c := by rw [hi, one_mul]
      _ = ai * (e - b * d) := by
        rw [h]
        ring
  let I : Ideal R := Ideal.span ({b, c} : Set R)
  let J : Ideal R := Ideal.span ({b, e} : Set R)
  have hBI : b ∈ I := Ideal.subset_span (show b ∈ ({b, c} : Set R) by simp)
  have hCI : c ∈ I := Ideal.subset_span (show c ∈ ({b, c} : Set R) by simp)
  have hBJ : b ∈ J := Ideal.subset_span (show b ∈ ({b, e} : Set R) by simp)
  have hEJ : e ∈ J := Ideal.subset_span (show e ∈ ({b, e} : Set R) by simp)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz' | hz'
    · rw [hz']
      exact hBJ
    · rw [Set.mem_singleton_iff.mp hz', hc]
      exact J.mul_mem_left ai (J.sub_mem hEJ (J.mul_mem_right d hBJ))
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz' | hz'
    · rw [hz']
      exact hBI
    · rw [Set.mem_singleton_iff.mp hz', h]
      exact I.add_mem (I.mul_mem_left a hCI) (I.mul_mem_right d hBI)

theorem firstUOriginalA_wire_eq_graph :
    firstUWireOnA K = firstUGraphOnA K := by
  let f := firstUOriginalARead K
  have hk : f (firstUProdF K) =
      f (firstUProdA K) * f (firstUProdWireC K) + f (firstUProdWireB K) * f (firstUProdD K) := by
    have h := congrArg f (firstUProd_wire_expansion K)
    simpa only [map_mul, map_add] using h
  exact firstU_same_wire_ideal_aux
    (f (firstUProdA K)) (f (firstUProdWireB K)) (f (firstUProdWireC K))
    (f (firstUProdD K)) (f (firstUProdF K)) (firstUOriginalAInv K) hk
    (firstUOriginalA_mul_inv K)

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

omit [CharZero K] in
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
