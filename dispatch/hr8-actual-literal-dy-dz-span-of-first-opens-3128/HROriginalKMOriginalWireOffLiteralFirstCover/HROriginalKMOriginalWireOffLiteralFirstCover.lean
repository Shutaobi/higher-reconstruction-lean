import HROriginalKMOriginalWireOffArcReads
import HROriginalKMOriginalWireOffRootFactors
import HROriginalKMOriginalWireOffPairedCoeffs
import HROriginalKMOriginalWireOffSupport

/-! Exact cover of the two original affine section opens by the
four first-wire coefficients, after the actual chosen arc. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffLiteralFirstCover
open Weyl HROriginalKMOriginalWireArcEquation HROriginalWireOffArcReads
open HROriginalWireOffRootFactors HROriginalWireOffPairedCoeffs HROriginalWireOffSupport
open KMOverlap.UniversalSixth.HROriginalFirstVWireSide
universe u
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem affineWire_vanish_implies_actual_section
    (P : PrimeSpectrum (Surface c))
    (hA : wireToAffineArc c i hi (originalVWireSide K).a ∈ P.asIdeal)
    (hB : wireToAffineArc c i hi (originalVWireSide K).b ∈ P.asIdeal)
    (hC : wireToAffineArc c i hi (originalVWireSide K).c ∈ P.asIdeal)
    (hD : wireToAffineArc c i hi (originalVWireSide K).e ∈ P.asIdeal) :
    offSectionDy c ∈ P.asIdeal ∧ offSectionDz c ∈ P.asIdeal := by
  let r := arcWireRoot c
  let u := fun j : Fin 5 => arcWireDisk c (actualDiskCore c j)
  let t := arcWireDisk c (PowerSeries.X ^ 2)
  have hu (j : Fin 5) : r j = t * u j := by
    change arcWireDisk c (diskArc c j) = arcWireDisk c (PowerSeries.X ^ 2) * arcWireDisk c (actualDiskCore c j)
    rw [← map_mul, ← actualDiskRoot_factor]
  have hr : r 1 = -r 0 := by
    change arcWireDisk c (diskArc c 1) = -arcWireDisk c (diskArc c 0)
    rw [actualDiskRoot_firstMirror, map_neg]
  have h₂ : IsUnit (2 : Surface c) := by
    let η : K →+* Surface c := (arcWireDisk c).comp PowerSeries.C
    have h : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (by norm_num)
    simpa only [map_ofNat] using h.map η
  obtain ⟨h₃₄, h₄₅, h₅₃⟩ := actualDiskCore_posPairUnits c
  rw [arcWire_A_reads] at hA
  rw [arcWire_B_reads] at hB
  rw [arcWire_C_reads] at hC
  rw [arcWire_D_reads, pairedSigma5 r hr] at hD
  have hp := pairedOriginalP r hr (arcWireZ c)
  have hs := pairedOriginalS r hr (arcWireZ c)
  obtain ⟨hy, hz⟩ := pairedRoot_wire_zero_support P (arcWireX c i) (arcWireY c) (arcWireZ c)
      (r 0) (r 2) (r 3) (r 4) t (u 0) (u 2) (u 3) (u 4) (arcWireP c) (arcWireS c)
      (hu 0) (hu 2) (hu 3) (hu 4) h₂
      (by simpa only [u, map_add] using h₃₄.map (arcWireDisk c))
      (by simpa only [u, map_add] using h₄₅.map (arcWireDisk c))
      (by simpa only [u, map_add] using h₅₃.map (arcWireDisk c))
      hp hs hA hB hC hD
  rw [arcWire_dy_reads, arcWire_dz_reads]
  exact ⟨P.asIdeal.neg_mem hy, P.asIdeal.neg_mem hz⟩

theorem affineWire_actual_section_complement (P : PrimeSpectrum (Surface c))
    (h : offSectionDy c ∉ P.asIdeal ∨ offSectionDz c ∉ P.asIdeal) :
    wireToAffineArc c i hi (originalVWireSide K).a ∉ P.asIdeal ∨
    wireToAffineArc c i hi (originalVWireSide K).b ∉ P.asIdeal ∨
    wireToAffineArc c i hi (originalVWireSide K).c ∉ P.asIdeal ∨
    wireToAffineArc c i hi (originalVWireSide K).e ∉ P.asIdeal := by
  by_contra hn
  push_neg at hn
  obtain ⟨hy, hz⟩ := affineWire_vanish_implies_actual_section c i hi P hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  exact h.elim (fun he => he hy) (fun he => he hz)

#print axioms affineWire_vanish_implies_actual_section
#print axioms affineWire_actual_section_complement
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalWireOffLiteralFirstCover
