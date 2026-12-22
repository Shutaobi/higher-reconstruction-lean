import HigherReconstruction.HRMarkedCFKontsevichOrderedS2Correspondence31

/-! The full actual closed-boundary labels are finite, not a supplied
subset of surviving graphs. S2 uses the verified literal ordered
frame labels (including the gap for length zero); S1 is the actual
aerial subset of cardinal at least two. This only concerns labels. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical BigOperators
set_option maxHeartbeats 1450000

abbrev CFOriginalOrderedS1Label31 (b : ℕ) := {A : Finset (Fin (b+1)) // 2≤A.card}
abbrev CFOriginalCompactBoundaryLabels31 (b m : ℕ) :=
  CFKontsevichOrderedS2Label31 b m ⊕ CFOriginalOrderedS1Label31 b

def cfOriginalOrderedS2Fintype31 (b m : ℕ) : Fintype (CFKontsevichOrderedS2Label31 b m) := by
  let enc (p : CFKontsevichOrderedS2Label31 b m) : Finset (Fin (b+1)) × Fin (m+1) × Fin (m+1) :=
    (p.aerials,⟨p.before,by have := p.block_bound; omega⟩,⟨p.length,by have := p.block_bound; omega⟩)
  apply Fintype.ofInjective enc
  intro p q h
  exact cfKontsevichS2Label_ext31 (congrArg Prod.fst h)
    (congrArg (fun z : Finset (Fin (b+1)) × Fin (m+1) × Fin (m+1) => z.2.1.val) h)
    (congrArg (fun z : Finset (Fin (b+1)) × Fin (m+1) × Fin (m+1) => z.2.2.val) h)

def cfOriginalRealFaceFintype31 {b m : ℕ} (G : Codim b m) : Fintype (RealFace G) := by
  letI := cfOriginalOrderedS2Fintype31 b m
  exact Fintype.ofEquiv _ (cfOriginalRealFaceKontsevichS2Equiv31 G).symm

def cfOriginalCompactBoundaryFintype31 (b m : ℕ) : Fintype (CFOriginalCompactBoundaryLabels31 b m) := by
  letI := cfOriginalOrderedS2Fintype31 b m
  infer_instance

theorem cfOriginalRealFaceSum_read31 {V : Type*} [AddCommMonoid V] {b m : ℕ}
    (G : Codim b m) (f : RealFace G → V) :
    letI := cfOriginalRealFaceFintype31 G
    letI := cfOriginalOrderedS2Fintype31 b m
    (∑ F : RealFace G, f F) = ∑ p : CFKontsevichOrderedS2Label31 b m,
      f (cfKontsevichOrderedS2ToRealFace31 G p) := by
  letI := cfOriginalRealFaceFintype31 G
  letI := cfOriginalOrderedS2Fintype31 b m
  exact Fintype.sum_equiv (cfOriginalRealFaceKontsevichS2Equiv31 G) _ _
    (fun i => congrArg f ((cfOriginalRealFaceKontsevichS2Equiv31 G).symm_apply_apply i).symm)

theorem cfOriginalCompactBoundarySum_partition31 {V : Type*} [AddCommMonoid V] {b m : ℕ}
    (f : CFOriginalCompactBoundaryLabels31 b m → V) :
    letI := cfOriginalOrderedS2Fintype31 b m
    letI := cfOriginalCompactBoundaryFintype31 b m
    (∑ c : CFOriginalCompactBoundaryLabels31 b m, f c) =
      (∑ p : CFKontsevichOrderedS2Label31 b m, f (.inl p)) +
        (∑ q : CFOriginalOrderedS1Label31 b, f (.inr q)) := by
  letI := cfOriginalOrderedS2Fintype31 b m
  letI := cfOriginalCompactBoundaryFintype31 b m
  exact Fintype.sum_sum_type f

#print axioms cfOriginalOrderedS2Fintype31
#print axioms cfOriginalRealFaceSum_read31
#print axioms cfOriginalCompactBoundarySum_partition31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
