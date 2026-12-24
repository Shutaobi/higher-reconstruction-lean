import HigherReconstruction.PaperJoins.Sec031CFActualGlobalChartFromFinitePhysicalRelations
import HigherReconstruction.PaperJoins.Sec031ActualPhysicalDensityLinearIntegralsSupplyRelations

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
open Star NativeEdgeOrder31
open scoped Classical BigOperators
variable {K : Type} [Field K] [LinearOrder K]
local instance (b m : ℕ) : Fintype (Option (Top b m)) := Fintype.ofFinite _

private theorem original_density_atom31 {b m : ℕ} (i : Option (Top b m)) :
    rows K b m (originalDensityBasis31 (K:=K) i) = dens i := by
  classical
  change (∑ j : Option (Top b m), (if j=i then (1:K) else 0) • dens j) = _
  simp

variable [CharZero K]

/-- The chart supplied by the existing global finite consistency construction
agrees with the actual physical normalized moments on each ORIGINAL generator,
including the one-star kernel. Its chart is not an arbitrary replacement
chosen to satisfy an independently normalized graph read. -/
private theorem global_chart_original_density_read31
    (A : Star.Analytic K K) (τ : K) (hτ : τ ≠ 0)
    (w : (b m : ℕ) → Top b m → K)
    (ha : A.τ = τ) (hs : A.scalar = RingHom.id K)
    (hw : ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = w b m s)
    (b m : ℕ) (i : Option (Top b m)) :
    A.chart b m (dens i) = valAt τ (w b m) i := by
  cases i with
  | none =>
      by_cases hb : b=0
      · subst b
        have h := A.ordered m
        rw [ha] at h
        have ha' : A.chart 0 m (fun x => kernel (project x)) = τ^m/(m.factorial:K) :=
          (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).2
            (by simpa only [mul_comm] using h)
        simpa only [dens,valAt,if_pos rfl,kernel,cauchy,project] using ha'
      · simpa only [dens,valAt,if_neg hb] using A.zero b m
  | some s =>
      have h := hw b m s
      rw [framed_cf_weight] at h
      change A.scalar (A.chart b m (dens (some s)) /
        A.τ ^ Fintype.card (Slot b m)) = w b m s at h
      rw [hs, RingHom.id_apply, ha,
        (Fintype.card_congr (cfChartOrder b m)).trans (Fintype.card_fin _)] at h
      exact ((div_eq_iff (pow_ne_zero _ hτ)).mp h).trans (mul_comm _ _)

/-- Same original integrator on the entire actual finite density span,
not merely another chart whose top graph weights happen to agree. No
original graph, signed orientation, star kernel, or coefficient changes. -/
theorem supplied_CF_chart_agrees_with_same_physical_linear_density_integrals31
    (pos : (0:K) < 1) (τ : K) (hτ : τ ≠ 0)
    (w : (b m : ℕ) → Top b m → K)
    (J : ∀ b m, LinearMap.range (rows K b m) →ₗ[K] K)
    (read : ∀ b m (i : Option (Top b m)),
      J b m ((rows K b m).rangeRestrict (originalDensityBasis31 (K:=K) i)) = valAt τ (w b m) i) :
    ∃ A : Star.Analytic K K, A.τ = τ ∧ A.scalar = RingHom.id K ∧
      (∀ b m (z : LinearMap.range (rows K b m)), A.chart b m z.val = J b m z) ∧
      ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = w b m s := by
  classical
  obtain ⟨A,ha,hs,hspan,hw⟩ :=
    actual_linear_density_integrals_supply_one_CF_chart31 pos τ hτ w J read
  refine ⟨A,ha,hs,?_,hw⟩
  intro b m z
  obtain ⟨I,hI⟩ := hspan b m
  have atom (i : Option (Top b m)) :
      I ((rows K b m).rangeRestrict (originalDensityBasis31 (K:=K) i)) = J b m ((rows K b m).rangeRestrict (originalDensityBasis31 (K:=K) i)) := by
    calc
      _ = A.chart b m (dens i) := by
        rw [← hI ((rows K b m).rangeRestrict (originalDensityBasis31 (K:=K) i))]
        exact congrArg (A.chart b m) (original_density_atom31 (K:=K) i)
      _ = valAt τ (w b m) i := global_chart_original_density_read31 A τ hτ w ha hs hw b m i
      _ = _ := (read b m i).symm
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp z.property
  have zr : (rows K b m).rangeRestrict c = z := Subtype.ext hc
  rw [hI z, ← zr]
  have decomp : c = ∑ i : Option (Top b m), c i • (originalDensityBasis31 (K:=K) i) := by
    funext j
    simp [originalDensityBasis31, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  rw [decomp]
  simp only [map_sum, map_smul, atom]

#print axioms supplied_CF_chart_agrees_with_same_physical_linear_density_integrals31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
end
