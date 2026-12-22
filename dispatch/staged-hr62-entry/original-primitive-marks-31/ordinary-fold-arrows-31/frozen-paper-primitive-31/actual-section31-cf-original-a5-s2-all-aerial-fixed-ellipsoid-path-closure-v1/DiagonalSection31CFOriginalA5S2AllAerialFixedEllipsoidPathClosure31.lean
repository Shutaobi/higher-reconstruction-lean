import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialFixedEllipsoidPathContinuous31
import Mathlib.Topology.Order.DenselyOrdered

/-! The entire actual fixed-configuration scale path lands in the
range closure of the same ordered ARRTW doubled-open tuple. The
endpoint uses no fictitious configuration with positive heights at
zero. No assertion of a corner neighborhood or Stokes is made. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration Filter Topology
open scoped Classical

variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (h : F.Clean)
variable (x : (cfRealNearInner31 F h).X (K:=ℝ)) (y : (cfRealNearOuter31 F h).X (K:=ℝ))

theorem cf31A5AllAerialFixedEllipsoidPath_memClosure31
    (hAll : F.aerials = Finset.univ) (δ : ℝ) (hδ : 0 < δ)
    (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r)
    (r : Set.Ico (0:ℝ) δ) :
    cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps r ∈
      cf31ARRTWOpenEllipsoidClosure31 b m := by
  let T := cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps
  by_cases hr : 0 < r.val
  · apply subset_closure
    exact ⟨cfRealActualNearConfig31 F h x y r.val hr (gaps r.val hr r.property.2),
      (cf31A5AllAerialFixedEllipsoidPath_positiveRead31 F h x y hAll δ hδ gaps r hr).symm⟩
  · have hzero : r.val = 0 := le_antisymm (le_of_not_gt hr) r.property.1
    change T r ∈ closure (Set.range (cf31ARRTWOpenEllipsoid31 (b:=b) (m:=m)))
    apply mem_closure_iff.mpr
    intro W hW hrW
    have hT : Continuous T :=
      cf31A5AllAerialFixedEllipsoidPath_continuous31 F h x y hAll δ hδ gaps
    obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp (hW.preimage hT)
    have hrO : r.val ∈ O := by
      change r ∈ (Subtype.val : Set.Ico (0:ℝ) δ → ℝ) ⁻¹' O
      rw [he]
      exact hrW
    have hz : (0:ℝ) ∈ closure (Set.Ioo (0:ℝ) δ) := by
      rw [closure_Ioo hδ.ne]
      exact ⟨le_rfl,hδ.le⟩
    obtain ⟨s,hsO,hs⟩ := mem_closure_iff.mp hz O hO (hzero ▸ hrO)
    let s' : Set.Ico (0:ℝ) δ := ⟨s,hs.1.le,hs.2⟩
    have hp : 0 < s'.val := hs.1
    have hsW : T s' ∈ W := by
      change s' ∈ T ⁻¹' W
      rw [← he]
      exact hsO
    refine ⟨T s',hsW,?_⟩
    exact ⟨cfRealActualNearConfig31 F h x y s'.val hp (gaps s'.val hp s'.property.2),
      (cf31A5AllAerialFixedEllipsoidPath_positiveRead31 F h x y hAll δ hδ gaps s' hp).symm⟩

theorem cf31A5AllAerialFixedClosedCollar31
    (hAll : F.aerials = Finset.univ) :
    ∃ (δ : ℝ) (hδ : 0 < δ)
      (gaps : ∀ r : ℝ, 0 < r → r < δ → cf31A5AllAerialCollarAdmissible31 F h x y r)
      (κ : Set.Ico (0:ℝ) δ → cf31ARRTWOpenEllipsoidClosure31 b m),
      Continuous κ ∧
        (∀ r, (κ r).val = cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps r) ∧
        (∀ (r : Set.Ico (0:ℝ) δ) (hr : 0 < r.val),
          (κ r).val = cf31ARRTWOpenEllipsoid31
            (cfRealActualNearConfig31 F h x y r.val hr (gaps r.val hr r.property.2))) := by
  obtain ⟨δ,hδ,gaps⟩ := cfRealActualRawGaps_small31 (cfRealNearInner31 F h) (cfRealNearOuter31 F h)
    x y (cfRealExactGroundMark31 F)
  let κ (r : Set.Ico (0:ℝ) δ) : cf31ARRTWOpenEllipsoidClosure31 b m :=
    ⟨cf31A5AllAerialFixedEllipsoidPath31 F h x y hAll δ hδ gaps r,
      cf31A5AllAerialFixedEllipsoidPath_memClosure31 F h x y hAll δ hδ gaps r⟩
  refine ⟨δ,hδ,gaps,κ,?_,fun _ => rfl,?_⟩
  · exact continuous_induced_rng.mpr
      (cf31A5AllAerialFixedEllipsoidPath_continuous31 F h x y hAll δ hδ gaps)
  · intro r hr
    exact cf31A5AllAerialFixedEllipsoidPath_positiveRead31 F h x y hAll δ hδ gaps r hr

#print axioms cf31A5AllAerialFixedEllipsoidPath_memClosure31
#print axioms cf31A5AllAerialFixedClosedCollar31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
