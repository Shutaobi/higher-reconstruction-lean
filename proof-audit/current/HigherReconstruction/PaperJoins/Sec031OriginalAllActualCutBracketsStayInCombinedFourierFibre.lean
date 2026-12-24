import HigherReconstruction.PaperJoins.Sec031OriginalAllPositiveFourierAndGradeSupplyPrimitiveCuts
import HigherReconstruction.PaperJoins.Sec031ActualBothSingletonBracePeriodsAffine
import HigherReconstruction.PaperJoins.Sec031OriginalOddEmptySourceIsFullCliffordProduct
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow






/-- The actual Fourier label, not the exterior degree modulo two. -/
def originalFourierFibre31 (k S : Type) [Field k] (r : ℤ) :
    Submodule k (S×ℤ→₀k) where
  carrier := {x | ∀ a:S×ℤ,a.2 ≠ r → x a=0}
  zero_mem' := by intro a _; rfl
  add_mem' := by
    intro x y hx hy a ha
    exact (Finsupp.add_apply x y a).trans (by rw [hx a ha,hy a ha,add_zero])
  smul_mem' := by
    intro c x hx a ha
    exact (Finsupp.smul_apply c x a).trans (by rw [hx a ha,smul_zero])

def originalFourierShifted31 {k S : Type} [Field k] (r : ℤ)
    (f : Taylor.Co k (S×ℤ)) : Prop :=
  ∀w,f w ∈ originalFourierFibre31 k S ((w.map Prod.snd).sum+2*r)

section charges
variable {F S : Type} [Field F]

private theorem original_Fourier_list_sum31 {V B : Type} [AddCommGroup V] [Module F V]
    (D : Submodule F V) (L : List B) (G : B→V) (h : ∀b∈L,G b∈D) :
    (L.map G).sum∈D := by
  induction L with
  | nil => exact D.zero_mem
  | cons a L ih =>
    exact D.add_mem (h a (by simp)) (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))

/-- Actual Clifford brace, no grade, arity or vanishing assumption:
the two original Fourier shifts add through every genuine insertion.
Equally valid if a block is empty or is the true binary product. -/
theorem original_ordinary_brace_adds_exact_Fourier_shifts31
    (g : S×ℤ→ℤ) (q r s : ℤ) (f h : Taylor.Co F (S×ℤ))
    (hf : originalFourierShifted31 r f) (hh : originalFourierShifted31 s h) :
    originalFourierShifted31 (r+s) (Unsuspend.ordinaryBrace g q f h) := by
  classical
  intro w
  let D := originalFourierFibre31 F S ((w.map Prod.snd).sum+2*(r+s))
  unfold Unsuspend.ordinaryBrace
  apply original_Fourier_list_sum31 D
  rintro ⟨l,Y,R⟩ hc
  apply D.smul_mem
  rw [Finsupp.linearCombination_apply]
  apply D.sum_mem
  intro a ha
  apply D.smul_mem
  have ta : a.2=(Y.map Prod.snd).sum+2*s := by
    by_contra n
    exact (Finsupp.mem_support_iff.mp ha) (hh Y a n)
  have hw := Taylor.cuts_eq hc
  have eq : ((l++a::R).map Prod.snd).sum+2*r=(w.map Prod.snd).sum+2*(r+s) := by
    rw [←hw]
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  change f (l++a::R)∈originalFourierFibre31 F S ((w.map Prod.snd).sum+2*(r+s))
  rw [←eq]
  exact hf _

theorem original_QTwo_adds_exact_Fourier_shifts31
    (g : S×ℤ→ℤ) (p q r s : ℤ) (f h : Taylor.Co F (S×ℤ))
    (hf : originalFourierShifted31 r f) (hh : originalFourierShifted31 s h) :
    originalFourierShifted31 (r+s) (Unsuspend.Q₂ g p q f h) := by
  intro w
  let D := originalFourierFibre31 F S ((w.map Prod.snd).sum+2*(r+s))
  have a := original_ordinary_brace_adds_exact_Fourier_shifts31 g q r s f h hf hh w
  have b := original_ordinary_brace_adds_exact_Fourier_shifts31 g p s r h f hh hf w
  rw [add_comm s r] at b
  exact D.smul_mem _ (D.sub_mem a (D.smul_mem _ b))
end charges

/-- A single statement for every finite source list, including the
ORIGINAL full multiplication. No convention is smuggled in at n=0. -/
theorem original_odd_all_rows_including_empty_have_same_Fourier_shift31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I)) :
    originalFourierShifted31 ((X.map Weight.Key.r).sum) (physicalOddCF31 A o P X) := by
  classical
  induction X using List.ofFnRec with
  | h n X =>
    by_cases en : n=0
    · subst n
      let μ := actualOrdinaryOddProduct31 P
      have mu : physicalOddCF31 A o P []=μ := actual_empty_clifford_whole31 A o P
      simp only [List.ofFn_zero,List.map_nil,List.sum_nil,mu]
      intro w a ne
      by_contra ha
      have hm := (original_clifford_multiplication_actual_cut_rates31 P w a
        (Finsupp.mem_support_iff.mpr ha)).1
      exact ne (by simpa [charge,step] using hm)
    · have hn : 0<n := Nat.pos_of_ne_zero en
      have eq : ((List.ofFn X).map Weight.Key.r).sum=∑i,(X i).r := by
        rw [←List.ofFn_comp' X Weight.Key.r,Fin.sum_ofFn]
      intro w z ne
      by_contra hz
      have e := original_odd_all_physical_exact_Fourier_tag31 A o P hn X w z
        (Finsupp.mem_support_iff.mpr hz)
      exact ne (eq.symm ▸ e)

theorem original_actual_two_blocks_full_QTwo_on_one_Fourier_shift31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    (X Y : List (Weight.Key I)) :
    originalFourierShifted31 ((X.map Weight.Key.r).sum+(Y.map Weight.Key.r).sum)
      (Unsuspend.Q₂ (wt true P.g) (Grid.index X) (Grid.index Y)
        (physicalOddCF31 A o P X) (physicalOddCF31 A o P Y)) :=
  original_QTwo_adds_exact_Fourier_shifts31 _ _ _ _ _ _ _
    (original_odd_all_rows_including_empty_have_same_Fourier_shift31 A o P X)
    (original_odd_all_rows_including_empty_have_same_Fourier_shift31 A o P Y)

#print axioms original_actual_two_blocks_full_QTwo_on_one_Fourier_shift31
#print axioms original_ordinary_brace_adds_exact_Fourier_shifts31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
