import HigherReconstruction.PaperJoins.Sec033ActualOddRelativeInterpolationRowNormalization

/-! Remark3.3 actual original signed finite-ground odd extension preserves
relative balancing on arbitrary full cochains, not just the physical
Taylor coefficients of one chosen potential. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

omit [CharZero k] in
private theorem relativeOddGridScalar_ofFn33 (n N : ℕ) (w : Fin N → E P) :
    relativeOddGridScalar33 P n (List.ofFn w) =
      let d := 2*(n-1)+N
      ∑ v : Fin N → Fin (d+1),
        ∏ i, ∏ h : Fin (d+1), if h=v i then 1 else
          ((((w i).2%2:ℤ):k)/2-(h.val:k))/(((v i).val:k)-(h.val:k)) := by
  let V : (Σ M : ℕ, Fin M → E P) → k := fun a =>
    let d := 2*(n-1)+a.1
    ∑ v : Fin a.1 → Fin (d+1),
      ∏ i, ∏ h : Fin (d+1), if h=v i then 1 else
        ((((a.2 i).2%2:ℤ):k)/2-(h.val:k))/(((v i).val:k)-(h.val:k))
  have eq : (⟨(List.ofFn w).length,(List.ofFn w).get⟩ : Σ M : ℕ,Fin M → E P) = ⟨N,w⟩ :=
    List.equivSigmaTuple.apply_symm_apply ⟨N,w⟩
  exact congrArg V eq

omit [CharZero k] in
private theorem relativeOddGridScalar_tagged33 (n : ℕ) (w : List (PeriodTag33 P.S)) :
    relativeOddGridScalar33 P n (w.map (periodApplyTag33 2)) =
      relativeOddGridScalar33 P n (w.map Prod.fst) := by
  induction w using List.ofFnRec with
  | h N w =>
    rw [List.map_ofFn,List.map_ofFn,relativeOddGridScalar_ofFn33,relativeOddGridScalar_ofFn33]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.prod_congr rfl
    intro i _
    have h : ((periodApplyTag33 2 (w i)).2%2) = ((w i).1.2%2) := by
      change ((w i).1.2+2*(w i).2)%2=(w i).1.2%2
      omega
    simp only [Function.comp_apply,h]

omit [CharZero k] in
private theorem relativeOdd_even_tagged_iff33 (w : List (PeriodTag33 P.S)) :
    (∀ a∈w.map (periodApplyTag33 2),a.2%2=0) ↔ (∀ a∈w.map Prod.fst,a.2%2=0) := by
  constructor
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have e := h (periodApplyTag33 2 j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
    change (j.1.2+2*j.2)%2=0 at e
    omega
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have e := h j.1 (List.mem_map.mpr ⟨j,hj,rfl⟩)
    change (j.1.2+2*j.2)%2=0
    omega

omit [CharZero k] in
private theorem relativeOdd_ground_tagged33 (w : List (PeriodTag33 P.S)) :
    periodGround33 (w.map (periodApplyTag33 2)) = periodGround33 (w.map Prod.fst) := by
  simp only [periodGround33,plain,List.map_map,Function.comp_def,periodApplyTag33]

omit [CharZero k] in
private theorem relativeOdd_power_tagged33 (w : List (PeriodTag33 P.S)) :
    periodPower33 (w.map (periodApplyTag33 2)) =
      periodPower33 (w.map Prod.fst)+2*periodTagTotal33 w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons,power_cons33,periodApplyTag33,periodTags_total_cons33,ih]
    ring

omit [CharZero k] in
/-- Noη arbitrary even cochains produce *the original* odd integral
interpolated cochain with every central slot still balanced. -/
theorem originalOddIntegralExtension_relative33 {U : Arrays P} (hU : PeriodBalanced33 1 U) (n : ℕ) :
    PeriodBalanced33 2 (originalOddIntegralExtensionL31 P n U) := by
  apply periodBalanced_of_tagged33
  intro w
  have hE := relativeOdd_even_tagged_iff33 P w
  have hg := relativeOdd_ground_tagged33 P w
  have hp := relativeOdd_power_tagged33 P w
  by_cases h : ∀ a∈w.map Prod.fst,a.2%2=0
  · rw [actual_odd_relative_existing_even_branch33 P hU n _ (hE.mpr h),
      actual_odd_relative_existing_even_branch33 P hU n _ h,hg,hp,shift_join]
  · have h' : ¬ ∀ a∈w.map (periodApplyTag33 2),a.2%2=0 := fun t => h (hE.mp t)
    have hs : Weight.χ k (Characteristic.Unfold.cross true (fun a:P.S=>(P.size a:ℤ)) (w.map (periodApplyTag33 2))) =
        Weight.χ k (Characteristic.Unfold.cross true (fun a:P.S=>(P.size a:ℤ)) (w.map Prod.fst)) :=
      relative_odd_cross_sign_tagged33 (fun a => (P.size a:ℤ)) w
    rw [actual_odd_relative_existing_mixed_branch33 P hU n _ h',
      actual_odd_relative_existing_mixed_branch33 P hU n _ h,hs,relativeOddGridScalar_tagged33,
      hg,hp,map_smul,shift_join]

/-- Simultaneously the actual original suspension convention and finite
odd interpolation preserve period balance. -/
theorem originalSignedArityLift_relative33 {U : Arrays P} (hU : PeriodBalanced33 1 U) (n : ℕ) :
    PeriodBalanced33 2 (originalSignedArityLift31 P n U) := by
  change PeriodBalanced33 2 (Unsuspend.move (wt true P.g)
    (originalOddIntegralExtensionL31 P n (Unsuspend.move (Unsuspend.susp P) U)))
  exact relative_move_preserves_balancing33 true P.g 2 (by decide)
    (originalOddIntegralExtension_relative33 P
      (relative_move_preserves_balancing33 false P.g 1 (by decide) hU) n)

#print axioms originalOddIntegralExtension_relative33
#print axioms originalSignedArityLift_relative33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
