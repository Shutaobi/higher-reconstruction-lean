import D5GeoKMUniversalSixthActualChart

/-! The actual original first K–M ambient chart u=1, before a graph-closure
claim: with V=v/u the incidence equations are B−VA and C+VD, for the
literal A,B,C,D of AC+BD. Eliminating the original X̂,Ŷ gives the
C_u carried by the same V,Ẑ,b_i and A. This leaf constructs the
forward arrow on the literal cut. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def oldUS : OldUBase K := oldUSigma K 1 * oldUZ K - oldUSigma K 3

theorem oldUQ_original : oldUQ K = oldUZ K * oldUS K + oldUSigma K 5 := by
  unfold oldUQ oldUS
  ring

abbrev FirstUProduct := MvPolynomial Bool (OldUBase K)
def firstUProdX : FirstUProduct K := MvPolynomial.X false
def firstUProdY : FirstUProduct K := MvPolynomial.X true
def firstUProdA : FirstUProduct K := firstUProdX K - MvPolynomial.C (oldUP K)
def firstUProdB : FirstUProduct K := firstUProdY K - MvPolynomial.C (oldUS K)
def firstUProdC : FirstUProduct K := firstUProdX K + MvPolynomial.C (oldUP K)
def firstUProdD : FirstUProduct K :=
  MvPolynomial.C (oldUZ K) * (firstUProdY K + MvPolynomial.C (oldUS K)) +
    MvPolynomial.C (2 * oldUSigma K 5)

def firstUProdF : FirstUProduct K := firstUProdA K * firstUProdC K + firstUProdB K * firstUProdD K
def firstUProdWireB : FirstUProduct K :=
  firstUProdB K - MvPolynomial.C (oldUV K) * firstUProdA K
def firstUProdWireC : FirstUProduct K :=
  firstUProdC K + MvPolynomial.C (oldUV K) * firstUProdD K
def firstUProdWireIdeal : Ideal (FirstUProduct K) :=
  Ideal.span ({firstUProdWireB K, firstUProdWireC K} : Set (FirstUProduct K))

theorem firstUProd_wire_expansion :
    firstUProdF K =
      firstUProdA K * firstUProdWireC K + firstUProdWireB K * firstUProdD K := by
  unfold firstUProdF firstUProdWireC firstUProdWireB
  ring

theorem firstUProdF_mem_wire : firstUProdF K ∈ firstUProdWireIdeal K := by
  rw [firstUProd_wire_expansion]
  have hb : firstUProdWireB K ∈ firstUProdWireIdeal K := Ideal.subset_span (by simp)
  have hc : firstUProdWireC K ∈ firstUProdWireIdeal K := Ideal.subset_span (by simp)
  exact (firstUProdWireIdeal K).add_mem ((firstUProdWireIdeal K).mul_mem_left _ hc)
    ((firstUProdWireIdeal K).mul_mem_right _ hb)

abbrev FirstUProductCut := FirstUProduct K ⧸ firstUProdWireIdeal K
def firstUProductCutRead : FirstUProduct K →+* FirstUProductCut K :=
  Ideal.Quotient.mk (firstUProdWireIdeal K)

private def firstURawToChart_var : Bool → OldUChart K
  | false => oldUA K + oldUCoeff K (oldUP K)
  | true => oldUCoeff K (oldUV K) * oldUA K + oldUCoeff K (oldUS K)

def firstURawToChart : FirstUProduct K →+* OldUChart K :=
  MvPolynomial.eval₂Hom (oldUCoeff K) (firstURawToChart_var K)

theorem firstURawToChart_C (b : OldUBase K) :
    firstURawToChart K (MvPolynomial.C b) = oldUCoeff K b :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem firstURawToChart_X :
    firstURawToChart K (firstUProdX K) = oldUA K + oldUCoeff K (oldUP K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem firstURawToChart_Y :
    firstURawToChart K (firstUProdY K) =
      oldUCoeff K (oldUV K) * oldUA K + oldUCoeff K (oldUS K) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem firstURawToChart_A : firstURawToChart K (firstUProdA K) = oldUA K := by
  rw [firstUProdA, map_sub, firstURawToChart_X, firstURawToChart_C, add_sub_cancel_right]

private theorem firstURawToChart_B :
    firstURawToChart K (firstUProdB K) = oldUCoeff K (oldUV K) * oldUA K := by
  rw [firstUProdB, map_sub, firstURawToChart_Y, firstURawToChart_C, add_sub_cancel_right]

private theorem firstURawToChart_innerC :
    firstURawToChart K (firstUProdC K) = oldUA K + 2 * oldUCoeff K (oldUP K) := by
  rw [firstUProdC, map_add, firstURawToChart_X, firstURawToChart_C]
  ring

private theorem firstURawToChart_D :
    firstURawToChart K (firstUProdD K) =
      oldUCoeff K (oldUV K) * oldUA K * oldUCoeff K (oldUZ K) + 2 * oldUCoeff K (oldUQ K) := by
  simp only [firstUProdD, map_add, map_mul, map_ofNat, firstURawToChart_C, firstURawToChart_Y]
  simp only [oldUQ_original, map_add, map_mul]
  ring

private theorem firstURawToChart_wireB : firstURawToChart K (firstUProdWireB K) = 0 := by
  rw [firstUProdWireB, map_sub, map_mul, firstURawToChart_B, firstURawToChart_C, firstURawToChart_A,
    sub_self]

private theorem firstURawToChart_wireC : firstURawToChart K (firstUProdWireC K) = 0 := by
  rw [firstUProdWireC, map_add, map_mul, firstURawToChart_innerC, firstURawToChart_C, firstURawToChart_D]
  calc
    _ = oldUA K * oldUCoeff K (oldUH K) + oldUCoeff K (2 * (oldUP K + oldUV K * oldUQ K)) := by
      simp only [oldUH, map_add, map_mul, map_one, map_pow, map_ofNat]
      ring
    _ = 0 := actual_oldU_rel K

private theorem firstURawToChart_kills :
    firstUProdWireIdeal K ≤ RingHom.ker (firstURawToChart K) := by
  apply Ideal.span_le.mpr
  intro z hz
  rcases Set.mem_insert_iff.mp hz with h | h
  · exact RingHom.mem_ker.mpr (h ▸ firstURawToChart_wireB K)
  · have e : z = firstUProdWireC K := Set.mem_singleton_iff.mp h
    exact RingHom.mem_ker.mpr (e ▸ firstURawToChart_wireC K)

def firstUProductCutToChart : FirstUProductCut K →+* OldUChart K :=
  Ideal.Quotient.lift (firstUProdWireIdeal K) (firstURawToChart K)
    (fun _ h => RingHom.mem_ker.mp (firstURawToChart_kills K h))

theorem firstUProductCutToChart_read (a : FirstUProduct K) :
    firstUProductCutToChart K (firstUProductCutRead K a) = firstURawToChart K a :=
  Ideal.Quotient.lift_mk _ _ _

#print axioms firstUProdF_mem_wire
#print axioms firstURawToChart_C
#print axioms firstURawToChart_X
#print axioms firstURawToChart_Y
#print axioms firstURawToChart_A
#print axioms firstUProductCutToChart_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
