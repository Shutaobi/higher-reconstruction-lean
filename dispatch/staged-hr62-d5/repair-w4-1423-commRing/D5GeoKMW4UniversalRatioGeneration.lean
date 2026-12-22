import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
One side of the fourth standard open in the original universal K–M graph.
On v=1, u₁,u₂,u₃,v₄ are nonzero. B4 is the flattened polynomial
presentation of C_v[ξ₁,ξ₂,ξ₃,η₄] with its old relation
x′y′+2P_v=0. The ratio variables are v₁/u₁, v₂/u₂, v₃/u₃, u₄/v₄,
not fresh ratios attached to a different resolution.

The concrete algebra below proves generation and the proposed equations
under B4→E4. It does not claim to have realized the original scheme.
For the actual original graph reading γ:B4→C_v[P_v⁻¹] over C, the
dense factorization uses p₄=(ℓ₄ℓ₅)/y′, q₄=y′/ℓ₅. These are defined
there since ℓ₅ and y′ are units there. The old x′ substitution agrees
because x′y′=−2P_v there. Each old ratio reading then agrees; the exact
dependent equation is γ=σ.comp ambientToE4 for σ:E4→C_v[P_v⁻¹] with
those images of p₄,q₄ and the old Cartan readings. This gives
ker(ambientToE4) ≤ ker γ for the original dense reading. Identification
of that γ with the graph closure's affine restriction is not presumed.
For the other kernel inclusion via the E4 localization, the remaining
typed algebra input is injectivity of
  algebraMap (E4 K) (Localization.Away (eCoeff K (vProduct K))).
It should follow by eliminating b₄=p₄q₄−U over the universal domain
and checking P_v≠0 there, not by cancelling in a special fiber.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal

universe u
variable (K : Type u) [CommRing K]

/-- none is U; some j is b_(j+1). -/
abbrev Cartan := MvPolynomial (Option (Fin 5)) K
def ell (j : Fin 5) : Cartan K :=
  MvPolynomial.X none + MvPolynomial.X (some j)
def headProduct : Cartan K := ell K 0 * ell K 1 * ell K 2
def vProduct : Cartan K := headProduct K * ell K 3 * ell K 4

abbrev PivotPoly := MvPolynomial Bool (Cartan K)
def pivotIdeal : Ideal (PivotPoly K) :=
  Ideal.span ({(MvPolynomial.X false : PivotPoly K) * (MvPolynomial.X true : PivotPoly K) -
    (MvPolynomial.C (ell K 3) : PivotPoly K)} : Set (PivotPoly K))
abbrev E4 := PivotPoly K ⧸ pivotIdeal K
def eMk : PivotPoly K →+* E4 K := Ideal.Quotient.mk (pivotIdeal K)
def eCoeff : Cartan K →+* E4 K := (eMk K).comp MvPolynomial.C
def p4 : E4 K := eMk K (MvPolynomial.X false)
def q4 : E4 K := eMk K (MvPolynomial.X true)

theorem universal_w4_pq : p4 K * q4 K = eCoeff K (ell K 3) := by
  apply sub_eq_zero.mp
  change eMk K (MvPolynomial.X false) * eMk K (MvPolynomial.X true) -
    eMk K (MvPolynomial.C (ell K 3)) = 0
  rw [← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

inductive OldVar
  | xPrime | yPrime | xi1 | xi2 | xi3 | eta4
  deriving DecidableEq

abbrev BPoly := MvPolynomial OldVar (Cartan K)
def ambientRel : BPoly K :=
  MvPolynomial.X OldVar.xPrime * MvPolynomial.X OldVar.yPrime +
    MvPolynomial.C (2 * vProduct K)
def ambientIdeal : Ideal (BPoly K) :=
  Ideal.span ({ambientRel K} : Set (BPoly K))
abbrev B4 := BPoly K ⧸ ambientIdeal K
def bMk : BPoly K →+* B4 K := Ideal.Quotient.mk (ambientIdeal K)
def bCoeff : Cartan K →+* B4 K := (bMk K).comp MvPolynomial.C
def bVar (j : OldVar) : B4 K := bMk K (MvPolynomial.X j)

def ratioValue : OldVar → E4 K
  | .xPrime => -(2 * eCoeff K (headProduct K) * p4 K)
  | .yPrime => q4 K * eCoeff K (ell K 4)
  | .xi1 => p4 K * eCoeff K (ell K 1) * eCoeff K (ell K 2)
  | .xi2 => p4 K * eCoeff K (ell K 2)
  | .xi3 => p4 K
  | .eta4 => q4 K

private def rawRead : BPoly K →+* E4 K :=
  MvPolynomial.eval₂Hom (eCoeff K) (ratioValue K)
private theorem rawRead_C (a : Cartan K) :
    rawRead K (MvPolynomial.C a) = eCoeff K a := by
  simp only [rawRead, MvPolynomial.eval₂Hom_C]
private theorem rawRead_X (j : OldVar) :
    rawRead K (MvPolynomial.X j) = ratioValue K j := by
  simp only [rawRead, MvPolynomial.eval₂Hom_X']
private theorem rawRead_rel : rawRead K (ambientRel K) = 0 := by
  simp only [ambientRel, (rawRead K).map_add, (rawRead K).map_mul, rawRead_C, rawRead_X,
    ratioValue, vProduct, map_mul, map_ofNat]
  calc
    _ = 2 * eCoeff K (headProduct K) * (eCoeff K (ell K 3) - p4 K * q4 K) *
        eCoeff K (ell K 4) := by ring
    _ = 0 := by rw [universal_w4_pq, sub_self, mul_zero, zero_mul]
private theorem rawRead_kills : ambientIdeal K ≤ RingHom.ker (rawRead K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = ambientRel K := Set.mem_singleton_iff.mp hz
  subst z
  exact RingHom.mem_ker.mpr (rawRead_rel K)

def ambientToE4 : B4 K →+* E4 K :=
  Ideal.Quotient.lift (ambientIdeal K) (rawRead K)
    (fun _ h => RingHom.mem_ker.mp (rawRead_kills K h))
theorem universal_w4_read_coeff (a : Cartan K) :
    ambientToE4 K (bCoeff K a) = eCoeff K a := by
  simpa only [ambientToE4, bCoeff, RingHom.comp_apply, bMk, Ideal.Quotient.lift_mk]
    using rawRead_C K a
theorem universal_w4_read_ratio (j : OldVar) :
    ambientToE4 K (bVar K j) = ratioValue K j := by
  simpa only [ambientToE4, bVar, bMk, Ideal.Quotient.lift_mk] using rawRead_X K j

private def preimageVar : Bool → B4 K
  | false => bVar K OldVar.xi3
  | true => bVar K OldVar.eta4
private def backOnPolynomials : PivotPoly K →+* B4 K :=
  MvPolynomial.eval₂Hom (bCoeff K) (preimageVar K)
private theorem back_C (a : Cartan K) :
    backOnPolynomials K (MvPolynomial.C a) = bCoeff K a := by
  simp only [backOnPolynomials, MvPolynomial.eval₂Hom_C]
private theorem back_X (j : Bool) :
    backOnPolynomials K (MvPolynomial.X j) = preimageVar K j := by
  simp only [backOnPolynomials, MvPolynomial.eval₂Hom_X']

private theorem back_comp : (ambientToE4 K).comp (backOnPolynomials K) = eMk K := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change ambientToE4 K (backOnPolynomials K (MvPolynomial.C a)) = eCoeff K a
    rw [back_C, universal_w4_read_coeff]
  · intro j
    cases j
    · change ambientToE4 K (backOnPolynomials K (MvPolynomial.X false)) = p4 K
      rw [back_X]
      exact universal_w4_read_ratio K OldVar.xi3
    · change ambientToE4 K (backOnPolynomials K (MvPolynomial.X true)) = q4 K
      rw [back_X]
      exact universal_w4_read_ratio K OldVar.eta4

/-- Closed-chart candidate generation by the actual old coefficients, ξ₃ and η₄. -/
theorem universal_w4_ratio_generation : Function.Surjective (ambientToE4 K) := by
  intro z
  have hs : Function.Surjective (eMk K) := Ideal.Quotient.mk_surjective
  obtain ⟨f, hf⟩ := hs z
  refine ⟨backOnPolynomials K f, ?_⟩
  exact (congrArg (fun g : PivotPoly K →+* E4 K => g f) (back_comp K)).trans hf

/-- Proposed W4 equations on the original variables, before any localization. -/
def chartRatioIdeal : Ideal (B4 K) :=
  Ideal.span ({
    bVar K OldVar.xi1 - bVar K OldVar.xi2 * bCoeff K (ell K 1),
    bVar K OldVar.xi2 - bVar K OldVar.xi3 * bCoeff K (ell K 2),
    bVar K OldVar.xi3 * bVar K OldVar.eta4 - bCoeff K (ell K 3),
    bVar K OldVar.yPrime - bVar K OldVar.eta4 * bCoeff K (ell K 4),
    bVar K OldVar.xPrime + bCoeff K (2 * headProduct K) * bVar K OldVar.xi3
  } : Set (B4 K))

theorem universal_w4_generated_relations_killed : chartRatioIdeal K ≤ RingHom.ker (ambientToE4 K) := by
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · apply RingHom.mem_ker.mpr
    simp only [(ambientToE4 K).map_sub, (ambientToE4 K).map_mul,
      universal_w4_read_ratio, universal_w4_read_coeff, ratioValue]
    ring
  · apply RingHom.mem_ker.mpr
    simp only [(ambientToE4 K).map_sub, (ambientToE4 K).map_mul,
      universal_w4_read_ratio, universal_w4_read_coeff, ratioValue, sub_self]
  · apply RingHom.mem_ker.mpr
    simp only [(ambientToE4 K).map_sub, (ambientToE4 K).map_mul,
      universal_w4_read_ratio, universal_w4_read_coeff, ratioValue, universal_w4_pq, sub_self]
  · apply RingHom.mem_ker.mpr
    simp only [(ambientToE4 K).map_sub, (ambientToE4 K).map_mul,
      universal_w4_read_ratio, universal_w4_read_coeff, ratioValue, sub_self]
  · apply RingHom.mem_ker.mpr
    simp only [(ambientToE4 K).map_add, (ambientToE4 K).map_mul,
      universal_w4_read_ratio, universal_w4_read_coeff, ratioValue, map_mul, map_ofNat]
    ring

private theorem p_times_y_read (a : E4 K) :
    (p4 K * a) * (q4 K * eCoeff K (ell K 4)) =
      a * (eCoeff K (ell K 3) * eCoeff K (ell K 4)) := by
  calc
    _ = a * ((p4 K * q4 K) * eCoeff K (ell K 4)) := by ring
    _ = _ := by rw [universal_w4_pq K]

/-- First three dehomogenized y′ equations from the original graph, in E4. -/
theorem universal_w4_homogeneous_reads :
    ratioValue K OldVar.xi1 * ratioValue K OldVar.yPrime =
      eCoeff K (ell K 1 * ell K 2 * ell K 3 * ell K 4) ∧
    ratioValue K OldVar.xi2 * ratioValue K OldVar.yPrime =
      eCoeff K (ell K 2 * ell K 3 * ell K 4) ∧
    ratioValue K OldVar.xi3 * ratioValue K OldVar.yPrime =
      eCoeff K (ell K 3 * ell K 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ratioValue, map_mul, mul_assoc] using
      p_times_y_read K (eCoeff K (ell K 1) * eCoeff K (ell K 2))
  · simpa only [ratioValue, map_mul, mul_assoc] using p_times_y_read K (eCoeff K (ell K 2))
  · simpa only [ratioValue, map_mul, mul_one, one_mul] using p_times_y_read K (1 : E4 K)

abbrev E4Dense := Localization.Away (eCoeff K (vProduct K))
def denseCandidateReading : B4 K →+* E4Dense K :=
  (algebraMap (E4 K) (E4Dense K)).comp (ambientToE4 K)

/-- The elementary inclusion for the concrete candidate restriction.
The geometric use still needs the actual dense-factorization equality
in the file header, as opposed to declaring this candidate to be X_c. -/
theorem universal_w4_kernel_le_candidate_dense :
    RingHom.ker (ambientToE4 K) ≤ RingHom.ker (denseCandidateReading K) := by
  intro z hz
  apply RingHom.mem_ker.mpr
  change algebraMap (E4 K) (E4Dense K) (ambientToE4 K z) = 0
  rw [RingHom.mem_ker.mp hz, map_zero]

#print axioms universal_w4_pq
#print axioms universal_w4_read_ratio
#print axioms universal_w4_ratio_generation
#print axioms universal_w4_generated_relations_killed
#print axioms universal_w4_homogeneous_reads
#print axioms universal_w4_kernel_le_candidate_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
