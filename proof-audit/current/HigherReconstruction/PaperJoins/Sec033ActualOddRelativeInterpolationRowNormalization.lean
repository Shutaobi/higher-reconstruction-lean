import HigherReconstruction.PaperJoins.Sec033ActualEvenRelativeProjectionOnAllFilteredTails
import HigherReconstruction.PaperJoins.Sec033ActualSuspensionAndCrossSignRelativePeriod
import HigherReconstruction.PaperJoins.Sec031ActualCompletedOddTaylorWithFullRestrictionAndSourceKoszul

/-! Remark3.3: actual integral half-grid lift, when its input is a truly
period-balanced even array, has identical de-tagged coefficients in every
interpolation row of the existing physical operator. No new lift chosen. -/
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

omit [CharZero k] in
private theorem relative_relabel_shift_cancel33 (t q : ℤ) (z : E P →₀ k) :
    Finsupp.lmapDomain k k (fun a : E P => (a.1,2*a.2+q-2*t))
      (Characteristic.Unfold.shift t z) =
      Characteristic.Unfold.shift q (Characteristic.Unfold.double z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single a c =>
    rw [shift_single,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,double_single,shift_single]
    have he : (a.1,2*(a.2+t)+q-2*t) = (a.1,2*a.2+q) := Prod.ext rfl (by ring)
    rw [he]

omit [CharZero k] in
private theorem double_period_shift33 (t : ℤ) (z : E P →₀ k) :
    Characteristic.Unfold.double (Characteristic.Unfold.shift t z) =
      Characteristic.Unfold.shift (2*t) (Characteristic.Unfold.double z) := by
  simpa only [add_sub_cancel_right,Characteristic.Unfold.double] using relative_relabel_shift_cancel33 P t (2*t) z

omit [CharZero k] in
private theorem relative_ground_ofFn33 {N : ℕ} (w : Fin N → E P) :
    periodGround33 (List.ofFn w) = List.ofFn (fun i => ((w i).1,0)) := by
  rw [periodGround33,plain,List.map_ofFn,List.map_ofFn]
  rfl

omit [CharZero k] in
private theorem relative_power_ofFn33 {N : ℕ} (w : Fin N → E P) :
    periodPower33 (List.ofFn w) = ∑ i,(w i).2 := by
  simp [periodPower33,List.map_ofFn,List.sum_ofFn]

omit [CharZero k] in
private theorem relative_even_read_ofFn33 {U : Arrays P} (hU : PeriodBalanced33 1 U)
    {N : ℕ} (w : Fin N → E P) :
    U (List.ofFn w) = Characteristic.Unfold.shift (∑ i,(w i).2)
      (U (List.ofFn (fun i => ((w i).1,0)))) := by
  have h := congrFun (evenRelativeProjection_id33 hU) (List.ofFn w)
  rw [evenRelativeProjection_eval33,relative_power_ofFn33 P,relative_ground_ofFn33 P] at h
  exact h.symm

omit [CharZero k] in
/-- Actual mixed interpolation row: arbitrary shifts in the true sampled
even ground word cancel precisely with the real original exponent
compensation. The row reads the same normalized coefficient. -/
theorem actual_odd_relative_mixed_row33 {U : Arrays P} (hU : PeriodBalanced33 1 U)
    (w : List (E P)) (t : Fin w.length → ℤ) :
    Finsupp.lmapDomain k k (fun a : E P => (a.1,2*a.2+periodPower33 w-2*(∑ i,t i)))
      (U (List.ofFn fun i => ((w.get i).1,t i))) =
      Characteristic.Unfold.shift (periodPower33 w)
        (Characteristic.Unfold.double (U (periodGround33 w))) := by
  have hg : List.ofFn (fun i : Fin w.length => ((w.get i).1,0)) = periodGround33 w := by
    rw [← relative_ground_ofFn33 P w.get,List.ofFn_get]
  rw [relative_even_read_ofFn33 P hU,hg,relative_relabel_shift_cancel33]

omit [CharZero k] in
private theorem relative_half_power33 (w : List (E P)) (h : ∀ a∈w,a.2%2=0) :
    2*periodPower33 (w.map (fun a => (a.1,a.2/2))) = periodPower33 w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a List.mem_cons_self
    have hw := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons,power_cons33]
    omega

omit [CharZero k] in
/-- The genuine all-even branch of the original lift has the same
normalized pure coefficient, compensated by the actual total q power. -/
theorem actual_odd_relative_existing_even_branch33 {U : Arrays P} (hU : PeriodBalanced33 1 U)
    (n : ℕ) (w : List (E P)) (h : ∀ a∈w,a.2%2=0) :
    originalOddIntegralExtensionL31 P n U w =
      Characteristic.Unfold.shift (periodPower33 w)
        (Characteristic.Unfold.double (U (periodGround33 w))) := by
  change originalOddInterpolationReadL31 P n w U = _
  simp only [originalOddInterpolationReadL31,if_pos h,LinearMap.comp_apply,LinearMap.proj_apply]
  change Characteristic.Unfold.double (U (w.map (fun a => (a.1,a.2/2)))) = _
  have ht := congrFun (evenRelativeProjection_id33 hU) (w.map (fun a : E P => (a.1,a.2/2)))
  have hg : periodGround33 (w.map (fun a : E P => (a.1,a.2/2))) = periodGround33 w := by
    simp only [periodGround33,plain,List.map_map,Function.comp_def]
  rw [evenRelativeProjection_eval33,hg] at ht
  rw [← ht,double_period_shift33,relative_half_power33 P w h]

/-- Only the exact original interpolation scalar remains in a mixed row.
Defining its literal finite sum once does not choose a new interpolation. -/
def relativeOddGridScalar33 (n : ℕ) (w : List (E P)) : k :=
  let d := 2*(n-1)+w.length
  ∑ v : Fin w.length → Fin (d+1),
    ∏ i, ∏ h : Fin (d+1), if h=v i then 1 else
      ((((w.get i).2%2:ℤ):k)/2-(h.val:k))/(((v i).val:k)-(h.val:k))

omit [CharZero k] in
theorem actual_odd_relative_existing_mixed_branch33 {U : Arrays P} (hU : PeriodBalanced33 1 U)
    (n : ℕ) (w : List (E P)) (h : ¬ ∀ a∈w,a.2%2=0) :
    originalOddIntegralExtensionL31 P n U w =
      (Weight.χ k (Characteristic.Unfold.cross true (fun a:P.S=>(P.size a:ℤ)) w) *
        relativeOddGridScalar33 P n w) •
        Characteristic.Unfold.shift (periodPower33 w)
          (Characteristic.Unfold.double (U (periodGround33 w))) := by
  change originalOddInterpolationReadL31 P n w U = _
  simp only [originalOddInterpolationReadL31,if_neg h,LinearMap.smul_apply,LinearMap.sum_apply,
    LinearMap.comp_apply,LinearMap.proj_apply]
  let d := 2*(n-1)+w.length
  let weight (v : Fin w.length → Fin (d+1)) : k :=
    ∏ i, ∏ h : Fin (d+1), if h=v i then 1 else
      ((((w.get i).2%2:ℤ):k)/2-(h.val:k))/(((v i).val:k)-(h.val:k))
  let t (v : Fin w.length → Fin (d+1)) (i : Fin w.length) : ℤ :=
    (w.get i).2/2+((v i).val:ℤ)
  change _ • (∑ v : Fin w.length → Fin (d+1), weight v •
      Finsupp.lmapDomain k k (fun a : E P => (a.1,2*a.2+periodPower33 w-2*(∑ i,t v i)))
        (U (List.ofFn fun i => ((w.get i).1,t v i)))) = _
  simp_rw [actual_odd_relative_mixed_row33 P hU w]
  rw [← Finset.sum_smul,smul_smul]
  rfl

#print axioms actual_odd_relative_mixed_row33
#print axioms actual_odd_relative_existing_even_branch33
#print axioms actual_odd_relative_existing_mixed_branch33
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
