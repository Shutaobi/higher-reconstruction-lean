import HigherReconstruction.HRMarkedCFKontsevichOrderedS2Labels31

/-! The original RealFace label is exactly the published ordered S2
label, with no additional scalar or geometric sign choice. The
quotient stability inequality is precisely the proper-cluster
condition once ground order and the new marker are fixed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} (G : Codim b m)
set_option maxHeartbeats 1500000

theorem cfKontsevichS2QuotientStable_iff_proper31 {n m a d : ℕ} (ha : a≤n) (hd : d≤m) :
    2≤2*(n-a)+(m-d+1) ↔ a+d<n+m := by omega

def cfKontsevichOrderedS2ToRealFace31 (p : CFKontsevichOrderedS2Label31 b m) : RealFace G where
  aerials := p.aerials
  grounds := cfKontsevichGroundBlock31 m p.before p.length
  before := p.before
  interval := fun j => by
    rw [cfKontsevichGroundBlock_card31 p.block_bound]
    exact cfKontsevichGroundBlock_mem31 j
  prefix_bound := by
    rw [cfKontsevichGroundBlock_card31 p.block_bound]
    exact p.block_bound
  nontrivial := by
    rw [cfKontsevichGroundBlock_card31 p.block_bound]
    exact p.inside_stable
  quotient_nontrivial := by
    rw [cfKontsevichGroundBlock_card31 p.block_bound]
    have ha : p.aerials.card≤b+1 := by simpa using p.aerials.card_le_univ
    have hb : p.length≤m := by have := p.block_bound; omega
    exact (cfKontsevichS2QuotientStable_iff_proper31 ha hb).mpr p.proper

def cfRealFaceToKontsevichOrderedS231 (F : RealFace G) : CFKontsevichOrderedS2Label31 b m where
  aerials := F.aerials
  before := F.before
  length := F.grounds.card
  block_bound := F.prefix_bound
  inside_stable := F.nontrivial
  proper := by
    have ha : F.aerials.card≤b+1 := by simpa using F.aerials.card_le_univ
    have hd : F.grounds.card≤m := by simpa using F.grounds.card_le_univ
    exact (cfKontsevichS2QuotientStable_iff_proper31 ha hd).mp F.quotient_nontrivial

theorem cfRealFace_labelExt31 (F H : RealFace G) (e : F.aerials=H.aerials)
    (f : F.grounds=H.grounds) (g : F.before=H.before) : F=H := by
  cases F
  cases H
  simp_all

def cfOriginalRealFaceKontsevichS2Equiv31 : RealFace G ≃ CFKontsevichOrderedS2Label31 b m where
  toFun := cfRealFaceToKontsevichOrderedS231 G
  invFun := cfKontsevichOrderedS2ToRealFace31 G
  left_inv F := by
    apply cfRealFace_labelExt31
    · rfl
    · ext j
      change j ∈ cfKontsevichGroundBlock31 m F.before F.grounds.card ↔ j ∈ F.grounds
      exact (cfKontsevichGroundBlock_mem31 j).trans (F.interval j).symm
    · rfl
  right_inv p := by
    apply cfKontsevichS2Label_ext31
    · rfl
    · rfl
    · exact cfKontsevichGroundBlock_card31 p.block_bound

theorem cfOriginalRealFaceKontsevichS2_exponent31 (p : CFKontsevichOrderedS2Label31 b m) :
    (cfKontsevichOrderedS2ToRealFace31 G p).exponent =
      (p.before:ℤ)*p.length+p.before+p.length := by
  change (p.before:ℤ)*(cfKontsevichGroundBlock31 m p.before p.length).card+p.before+
    (cfKontsevichGroundBlock31 m p.before p.length).card = _
  rw [cfKontsevichGroundBlock_card31 p.block_bound]

#print axioms cfKontsevichS2QuotientStable_iff_proper31
#print axioms cfOriginalRealFaceKontsevichS2Equiv31
#print axioms cfOriginalRealFaceKontsevichS2_exponent31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
