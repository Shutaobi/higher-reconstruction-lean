import HigherReconstruction.PaperJoins.Sec081D5OriginalResidueKoszulFourWedges
import HigherReconstruction.HAExact

/-! The exceptional H₁ class for the exact original hypersurface cut, and
the genuinely exact degree-three and degree-four tail. No flatness over R is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 130000
namespace HigherReconstruction.D5Contact.Formal.Geometry.First
open Cech
attribute [local instance] four
variable {K : Type} [Field K] [CharZero K]

abbrev originalPVExceptionalVector22 (c : K) : Formal.V → S K :=
  fun i => OrdinaryFamilyJet.divideTail i (H_c c)

private theorem originalPVExceptionalDot22 (c : K) :
    originalResidueCoordinateDual22 K (originalPVExceptionalVector22 c) = H_c c := by
  let q := originalPVExceptionalVector22 c
  change (MvPowerSeries.X Formal.V.t : S K) * q .t + MvPowerSeries.X Formal.V.y * q .y +
    MvPowerSeries.X Formal.V.z * q .z + MvPowerSeries.X Formal.V.x * q .x = _
  exact (OrdinaryFamilyJet.ordinary_coordinate_division _ (QuotientLift.H_c_constant_zero c)).symm

omit [CharZero K] in
private theorem originalPVDotConstant22 (w : Formal.V → S K) :
    MvPowerSeries.constantCoeff (originalResidueCoordinateDual22 K w) = 0 := by
  change MvPowerSeries.constantCoeff ((MvPowerSeries.X Formal.V.t : S K) * w .t +
    MvPowerSeries.X Formal.V.y * w .y + MvPowerSeries.X Formal.V.z * w .z +
    MvPowerSeries.X Formal.V.x * w .x) = _
  simp

/-- Every cycle in the cut lies in boundaries plus the class of the original
divided tails. The sole exactness input is BEFORE cutting by H_c. -/
theorem originalHcPVExceptionalGenerates22 (c : K)
    {E : Type} [AddCommGroup E] [Module (S K) E]
    (d₂ : E →ₗ[S K] (Formal.V → S K))
    (before : Function.Exact d₂ (originalResidueCoordinateDual22 K))
    (v : Time.Mod (H_c c) (Formal.V → S K))
    (cycle : Time.cut (H_c c) (originalResidueCoordinateDual22 K) v = 0) :
    ∃ w : Time.Mod (H_c c) E, ∃ l : S K, v = Time.cut (H_c c) d₂ w +
      l • Time.reduce (H_c c) _ (originalPVExceptionalVector22 c) := by
  let q := originalPVExceptionalVector22 c
  let b := originalResidueCoordinateDual22 K
  obtain ⟨v,rfl⟩ := Time.onto (H_c c) _ v
  change Time.reduce (H_c c) (S K) (b v) = 0 at cycle
  obtain ⟨l,hl⟩ := (Time.zero (H_c c) _).mp cycle
  have hl' : l * H_c c = b v := (mul_comm _ _).trans hl
  have hz : b (v - l • q) = 0 := by
    rw [map_sub, map_smul, show b q = H_c c from originalPVExceptionalDot22 c]
    exact sub_eq_zero.mpr hl'.symm
  obtain ⟨w,hw⟩ := (before _).mp hz
  refine ⟨Time.reduce (H_c c) E w,l,?_⟩
  rw [Time.cut_apply, hw, map_sub, map_smul, sub_add_cancel]

/-- The exception really occurs: q is a cycle and is never a boundary
for the reduction of a zero-composite Koszul predecessor. -/
theorem originalHcPVExceptionalNotBoundary22 (c : K)
    {E : Type} [AddCommGroup E] [Module (S K) E]
    (d₂ : E →ₗ[S K] (Formal.V → S K))
    (complex : ∀ w, originalResidueCoordinateDual22 K (d₂ w) = 0) :
    Time.cut (H_c c) (originalResidueCoordinateDual22 K)
      (Time.reduce (H_c c) _ (originalPVExceptionalVector22 c)) = 0 ∧
    ¬ ∃ w : Time.Mod (H_c c) E, Time.cut (H_c c) d₂ w =
        Time.reduce (H_c c) _ (originalPVExceptionalVector22 c) := by
  let q := originalPVExceptionalVector22 c
  let b := originalResidueCoordinateDual22 K
  constructor
  · rw [Time.cut_apply, originalPVExceptionalDot22]
    apply (Time.zero (H_c c) _).mpr
    exact ⟨1,mul_one _⟩
  · rintro ⟨w,hw⟩
    obtain ⟨w,rfl⟩ := Time.onto (H_c c) _ w
    change Time.reduce (H_c c) _ (d₂ w) = Time.reduce (H_c c) _ q at hw
    have hz : Time.reduce (H_c c) _ (q - d₂ w) = 0 := by
      rw [map_sub, hw, sub_self]
    obtain ⟨v,hv⟩ := (Time.zero (H_c c) _).mp hz
    have h := congrArg (fun z => b z) hv
    change b (H_c c • v) = b (q - d₂ w) at h
    rw [map_smul, map_sub, show b q = H_c c from originalPVExceptionalDot22 c,
      show b (d₂ w) = 0 from complex w, sub_zero] at h
    have h₁ : b v = 1 :=
      mul_left_cancel₀ (Local.H_nonzero c) (h.trans (mul_one _).symm)
    have h₀ := originalPVDotConstant22 v
    change MvPowerSeries.constantCoeff (b v) = 0 at h₀
    rw [h₁,map_one] at h₀
    exact one_ne_zero h₀

private theorem originalPVRegularCoordinates22 (c : K) (I : Type) :
    Time.Regular (H_c c) (I → S K) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (Local.H_nonzero c) (congrFun h i)

/-- These exactness and injectivity inputs are the ordinary regular-parameter
Koszul facts upstairs. Only multiplication by the actual nonzero H_c on
a free module is cancelled; the residue itself is never assumed H_c-regular. -/
theorem originalHcPVNonflatTail22 (c : K)
    (d₄ : (Fin 1 → S K) →ₗ[S K] (Fin 4 → S K))
    (d₃ : (Fin 4 → S K) →ₗ[S K] (Fin 6 → S K))
    (d₂ : (Fin 6 → S K) →ₗ[S K] (Formal.V → S K))
    (inj : Function.Injective d₄) (e₄₃ : Function.Exact d₄ d₃)
    (e₃₂ : Function.Exact d₃ d₂) :
    Function.Injective (Time.cut (H_c c) d₄) ∧
    Function.Exact (Time.cut (H_c c) d₄) (Time.cut (H_c c) d₃) :=
  ⟨Time.inject_cut inj e₄₃ (originalPVRegularCoordinates22 c (Fin 6)),
   Time.exact_cut e₄₃ e₃₂ (originalPVRegularCoordinates22 c Formal.V)⟩

end HigherReconstruction.D5Contact.Formal.Geometry.First
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVExceptionalGenerates22
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVExceptionalNotBoundary22
#print axioms HigherReconstruction.D5Contact.Formal.Geometry.First.originalHcPVNonflatTail22
