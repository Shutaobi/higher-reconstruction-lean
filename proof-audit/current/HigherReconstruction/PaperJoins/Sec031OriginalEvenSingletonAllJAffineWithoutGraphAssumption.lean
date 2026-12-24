import HigherReconstruction.PaperJoins.Sec031OriginalColouredStarAffineAndSignedFirst

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open scoped Classical BigOperators

section Signs
variable {I : Type} {m : ℕ}

private theorem ext_cross_period_add31 (c : Fin m → Option I) (d t : Fin m → ℤ) :
    CF.tensorCross c (fun i => d i+2*t i) = CF.tensorCross c d + 2*CF.tensorCross c t := by
  classical
  simp only [CF.tensorCross]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i<j
  · simp only [if_pos h]; ring
  · simp [h]

private def plainCross31 (t : Fin m → ℤ) : ℤ :=
  ∑ i : Fin m, ∑ j : Fin m, if i<j then t i else 0

private theorem susp_cross_period_add31 (d t : Fin m → ℤ) :
    CF.suspend (fun i => d i+2*t i) = CF.suspend d + 2*plainCross31 t := by
  classical
  simp only [CF.suspend,plainCross31]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i<j
  · simp only [if_pos h]; ring
  · simp [h]

variable {k : Type} [Field k] [Fintype I] [DecidableEq I]

/-- This includes the upper-source/aero contribution and the original
tensor and suspension conventions inside Tau.original. -/
theorem original_even_tau_graph_no_laurent_sign31 (a : ℤ)
    (c : Fin m → Option I) (d t : Fin m → ℤ) :
    koszulSign k (Star.Tau.original a c (fun i => d i+2*t i)) =
      koszulSign k (Star.Tau.original a c d) := by
  rw [Star.Tau.original_exact,Star.Tau.original_exact,
      ext_cross_period_add31,susp_cross_period_add31]
  apply HigherReconstruction.Characteristic.Unfold.sign_congr
  unfold Int.ModEq
  omega

private theorem true_letter_internal_even31 (P : Palette k I) (x : P.S) (t : ℤ) :
    Taylor.internal P false (x,t) = Taylor.internal P false (x,0) + 2*t := by
  unfold Taylor.internal HigherReconstruction.Characteristic.Unfold.wt
  dsimp only [step]
  omega

theorem original_cut_signs_invariant_all_even_laurent31 (P : Palette k I) (a : ℤ)
    (c : Fin m → Option I) (x : Fin m → P.S) (t : Fin m → ℤ) :
    koszulSign k (Star.Tau.original a c (fun i => Taylor.internal P false (x i,t i))) =
      koszulSign k (Star.Tau.original a c (fun i => Taylor.internal P false (x i,0))) ∧
    koszulSign k (Unsuspend.twist (Unsuspend.susp P) (List.ofFn fun i => (x i,t i))) =
      koszulSign k (Unsuspend.twist (Unsuspend.susp P) (List.ofFn fun i => (x i,0))) := by
  have hs : (fun i => Taylor.internal P false (x i,t i)) =
      fun i => Taylor.internal P false (x i,0) + 2*t i :=
    funext fun i => true_letter_internal_even31 P (x i) (t i)
  constructor
  · rw [hs]
    exact original_even_tau_graph_no_laurent_sign31 _ _ _ _
  · rw [Unsuspend.from_fin,Unsuspend.from_fin]
    change koszulSign k (CF.suspend (fun i => Taylor.internal P false (x i,t i))) =
      koszulSign k (CF.suspend (fun i => Taylor.internal P false (x i,0)))
    rw [hs,susp_cross_period_add31]
    apply HigherReconstruction.Characteristic.Unfold.sign_congr
    unfold Int.ModEq
    omega
end Signs

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open scoped Classical BigOperators


open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.FormalDiagonalHessian

universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K] {m : ℕ}

/-- Package the original finite graph expression before specializing the
list. This definition is exactly the RHS of the stored first, without
normalizing any exterior structure, basis, Finset or shift. -/
private def originalStarTupleNative31 (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (n : ℕ) (w : Fin n → E P) : E P →₀ k :=
  P.basic.repr (((Star.Occurrence.multiplicity j:k)*(n.factorial:k)⁻¹) •
    ∑ c ∈ Star.Occurrence.colourings j n,
      (Weight.χ k (Cut.reorderEuler o j) *
       koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (w i)))) •
      (aerialInput o k j * Star.hitProduct P c w))

private theorem original_first_from_sequence31 (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : List (E P)) :
    first o P j w = originalStarTupleNative31 o P j w.length w.get := rfl

/-- The dependent transport is performed with opaque arbitrary functions, never
on the unfolded angular exterior algebra. -/
private theorem native_tuple_roundtrip31 {S V : Type} {n : ℕ}
    (F : (p : ℕ) → (Fin p → S) → V) (w : Fin n → S) :
    F (List.ofFn w).length (List.ofFn w).get = F n w := by
  have he : (⟨(List.ofFn w).length,(List.ofFn w).get⟩ : Σ p,Fin p → S) = ⟨n,w⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨n,w⟩
  exact congrArg (fun z : Σ p,Fin p → S => F z.1 z.2) he

private theorem genuine_first_on_tuple31 (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (w : Fin m → E P) :
    first o P j (List.ofFn w) = originalStarTupleNative31 o P j m w :=
  (original_first_from_sequence31 o P j _).trans
    (native_tuple_roundtrip31 (originalStarTupleNative31 o P j) w)

/-- A constructive degree-one witness for the ACTUAL ordinary first Taylor
array, every paper input j, all ground PBW labels, all integer powers at once.
No arbitrary extension to the odd algebra and no cohomology representative. -/
theorem original_CF_even_singleton_total_affine31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (j : Weight.Key I) (x : Fin m → P.S) :
    ∃ v : (Fin m → Option I) → (E P →₀ k), ∀ t : Fin m → ℤ,
      Unsuspend.component A o P [j] (List.ofFn fun i => (x i,t i)) =
        shift (∑ i,t i) (∑ c ∈ Star.Occurrence.colourings j m,
          (if (none : Option I) ∈ j.s then ∑ i,if c i=none then (t i:k) else 0 else 1) • v c) := by
  classical
  let w (t : Fin m → ℤ) (i : Fin m) : E P := (x i,t i)
  let τ := koszulSign k (Unsuspend.twist (Unsuspend.susp P) (List.ofFn (w 0)))
  let α := (Star.Occurrence.multiplicity j:k)*(m.factorial:k)⁻¹
  let σ (c : Fin m → Option I) := Weight.χ k (Cut.reorderEuler o j) *
       koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (x i,0)))
  let h (c : Fin m → Option I) := ∑ i,periodFlag (c i)
  let b (c : Fin m → Option I) := (aerialInput o k j *
        (List.ofFn fun i => Star.groundResidual31 P (c i) (x i)).prod)
  let v (c : Fin m → Option I) := τ • α • (σ c) • P.basic.repr (period k (-h c) • b c)
  refine ⟨v,?_⟩
  intro t
  let tot := ∑ i,t i
  let scalar (c : Fin m → Option I) : k :=
     if (none : Option I) ∈ j.s then ∑ i, if c i=none then (t i:k) else 0 else 1
  have paired := (original_cut_signs_invariant_all_even_laurent31 P (aero j).1
      (fun _ : Fin m => (none : Option I)) x t).2
  change koszulSign k (Unsuspend.twist (Unsuspend.susp P) (List.ofFn (w t))) = τ at paired
  have named := original_signed_component_is_graph_first31 A o P j (List.ofFn (w t))
  rw [paired] at named
  have invol : τ * τ = 1 := Weight.sign_square _
  have U : Unsuspend.component A o P [j] (List.ofFn (w t)) = τ • first o P j (List.ofFn (w t)) := by
    rw [← named,← mul_smul,invol,one_smul]
  have term (c : Fin m → Option I) (hc : c∈Star.Occurrence.colourings j m) :
      P.basic.repr (aerialInput o k j * Star.hitProduct P c (w t)) =
        scalar c • shift tot (P.basic.repr (period k (-h c) • b c)) := by
    change P.basic.repr (aerialInput o k j * Star.hitProduct P c (fun i => (x i,t i))) = _
    rw [Star.original_cf_coloured_star_affine_periods31 P j c hc x t]
    change P.basic.repr (aerialInput o k j * (period k (tot-h c) •
      (scalar c • (List.ofFn fun i => Star.groundResidual31 P (c i) (x i)).prod))) = _
    rw [mul_smul_comm (period k _),mul_smul_comm (scalar c),smul_comm (period k _) (scalar c),
        map_smul,P.shift_basic,← mul_smul (period k tot),periods]
    rfl
  change Unsuspend.component A o P [j] (List.ofFn (w t)) =
       shift tot (∑ c ∈ Star.Occurrence.colourings j m,scalar c • v c)
  rw [U,genuine_first_on_tuple31]
  unfold originalStarTupleNative31
  let R : Exterior k I →ₗ[k] (E P →₀ k) := P.basic.repr.toLinearMap
  let M : (E P →₀ k) →ₗ[k] (E P →₀ k) := shift tot
  let T (c : Fin m → Option I) := Weight.χ k (Cut.reorderEuler o j) *
       koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (w t i)))
  change τ • R (α • ∑ c ∈ Star.Occurrence.colourings j m, T c •
      (aerialInput o k j * Star.hitProduct P c (w t))) =
      M (∑ c ∈ Star.Occurrence.colourings j m,scalar c • v c)
  rw [map_smul R, map_sum R, map_sum M]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  rw [map_smul R,map_smul M]
  change τ • α • (Weight.χ k (Cut.reorderEuler o j) *
      koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (w t i)))) •
      P.basic.repr (aerialInput o k j * Star.hitProduct P c (w t)) = scalar c • shift tot (v c)
  have tauEq := (original_cut_signs_invariant_all_even_laurent31 P (aero j).1 c x t).1
  change koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (w t i))) =
      koszulSign k (Star.Tau.original (aero j).1 c (fun i => Taylor.internal P false (x i,0))) at tauEq
  rw [tauEq,term c hc]
  change τ • α • σ c • scalar c • shift tot (P.basic.repr (period k (-h c) • b c)) =
      scalar c • shift tot (τ • α • σ c • P.basic.repr (period k (-h c) • b c))
  simp only [map_smul,← mul_smul]
  congr 1
  ac_rfl

#print axioms original_cut_signs_invariant_all_even_laurent31
#print axioms original_CF_even_singleton_total_affine31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
