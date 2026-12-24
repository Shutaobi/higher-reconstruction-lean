import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive
import HigherReconstruction.PaperJoins.Sec031ActualOddPrimitiveOverTheSpecifiedEvenFibre
import HigherReconstruction.HHAngularGraphFibre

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
open HigherReconstruction.OddRoof.DiscChart HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap
open PolyComparison PolyComparison.Flow
open scoped Classical BigOperators
universe u
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {K : Type u} [Field K] [LinearOrder K]

omit [CharZero k] in
private theorem native_letter_true_weight_gap31 (P : Palette k I) (z : E P) :
    Taylor.internal P true z-Taylor.exterior P z=z.2 := by
  unfold Taylor.internal Taylor.exterior HigherReconstruction.Characteristic.Unfold.wt Palette.g
  dsimp only [step]
  omega

omit [CharZero k] in
private theorem native_word_true_weight_gap31 (P : Palette k I) (w : List (E P)) :
    degree (Taylor.internal P true) w-degree (Taylor.exterior P) w=(w.map Prod.snd).sum := by
  induction w with
  | nil => simp [degree]
  | cons a w ih =>
    have ha := native_letter_true_weight_gap31 P a
    simp only [degree,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- Every nonzero odd graph output keeps the original three gradings,
including exact ground arity before passing to the support of the moved row.
This uses the actual even CF representative at the half-grid nodes and the
true physical Fourier character, not an inferred cohomology dimension. -/
theorem original_genuine_odd_all_physical_slices31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) :
    Slice P true (Grid.index (List.ofFn X)+1-(∑ i,intChange (X i)))
      (∑ i,intChange (X i)) (∑ i,extChange (X i)) (physicalOddCF31 A o P (List.ofFn X)) := by
  classical
  let js := List.ofFn X
  have evenG : HigherReconstruction.Characteristic.ArrayGraded (wt false P.g)
      (Grid.index js) (Unsuspend.component A o P js) := by
    rw [←Unsuspend.undo_taylor A o P]
    exact Unsuspend.shunt_graded (Unsuspend.susp P) (Grid.index js) _
      (Unsuspend.taylor_typed A o P js)
  intro w z hz
  have ar : (w.length:ℤ)=Grid.index js+1-(∑ i,intChange (X i)) := by
    by_contra bad
    have vanish (v : List (E P)) (len : v.length=w.length) : Unsuspend.component A o P js v=0 := by
      ext a
      change Unsuspend.component A o P js v a=0
      by_contra ne
      have mem := Finsupp.mem_support_iff.mpr ne
      have one := change_of_grade P evenG mem
      have two := (NativePolynomialPost31.component_rates31 A o P hn X v a mem).1
      rw [len] at one
      apply bad
      omega
    have half : Unsuspend.component A o P js (w.map (fun a : E P => (a.1,a.2/2)))=0 :=
      vanish _ (by simp)
    have sample (t : Fin w.length→ℤ) :
        Unsuspend.component A o P js (List.ofFn fun i : Fin w.length => ((w.get i).1,t i))=0 :=
      vanish _ (by simp)
    have zero : physicalOddCF31 A o P js w=0 := by
      unfold physicalOddCF31
      dsimp only
      split
      next _ =>
        change (Finsupp.lmapDomain k k (fun a : E P => (a.1,2*a.2)))
          (Unsuspend.component A o P js (w.map fun a : E P => (a.1,a.2/2)))=0
        rw [half,map_zero]
      next _ =>
        simp only [sample,map_zero,smul_zero,Finset.sum_const_zero]
    have contradicts := Finsupp.mem_support_iff.mp hz
    exact contradicts (by change physicalOddCF31 A o P js w z=0; simp only [zero,Finsupp.zero_apply])
  have iq := change_of_grade P (original_physical_odd_all_graded31 A o P js) hz
  have hi : Taylor.changeInt P true w z=∑ i,intChange (X i) := by omega
  have fq := original_odd_all_physical_exact_Fourier_tag31 A o P hn X w z hz
  have sourceGap : (∑ i,intChange (X i))-(∑ i,extChange (X i))=2*(∑ i,(X i).r) := by
    simpa only [Ordinary.label,List.map_ofFn, Function.comp_def,List.sum_ofFn]
      using Ordinary.key_gap (List.ofFn X)
  have internalGap : Taylor.changeInt P true w z-Taylor.changeExt P w z=
      z.2-(w.map Prod.snd).sum := by
    have h1 := native_letter_true_weight_gap31 P z
    have h2 := native_word_true_weight_gap31 P w
    unfold Taylor.changeInt Taylor.changeExt
    omega
  exact ⟨ar,hi,by omega⟩

/-- Moving to the genuine suspended convention acts by the native word sign
and hence preserves the original precise tridegree, for all positive rows. -/
theorem original_moved_all_physical_slices31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) {n : ℕ} (hn : 0<n) (X : Fin n→Weight.Key I) :
    let U := physicalOddCF31 A o P (List.ofFn X)
    Slice P true (Grid.index (List.ofFn X)+1-(∑ i,intChange (X i)))
      (∑ i,intChange (X i)) (∑ i,extChange (X i)) (Unsuspend.move (wt true P.g) U) := by
  dsimp only
  intro w z hz
  apply original_genuine_odd_all_physical_slices31 A o P hn X w z
  apply Finsupp.mem_support_iff.mpr
  intro none
  apply Finsupp.mem_support_iff.mp hz
  change (koszulSign k _ • physicalOddCF31 A o P (List.ofFn X) w) z=0
  simp only [Finsupp.smul_apply,none,smul_zero]

/-- The very primitive in the canonical zero-restriction-fibre, not just
some primitive in abstract cohomology, is in the exact decremented slice. -/
theorem actual_normalized_odd_primitive_same_slice31 (P : Palette k I) {m u e p : ℤ}
    {f : Arrays P} (hf : Slice P true m u e f) :
    Slice P true (m-1) u e (normalizedOddH31 P p f) := by
  classical
  rw [normalizedOddH_eval31]
  have l := slice_totalH P hf p
  have r := slice_back P (slice_restrict P l) (p-1)
  intro w z hz
  by_cases hl : z∈(totalH P p f w).support
  · exact l w z hl
  by_cases hr : z∈(back P (p-1) (restrict P (totalH P p f)) w).support
  · exact r w z hr
  apply False.elim
  apply Finsupp.mem_support_iff.mp hz
  change (totalH P p f w-back P (p-1) (restrict P (totalH P p f)) w) z=0
  rw [Finsupp.sub_apply,Finsupp.notMem_support_iff.mp hl,Finsupp.notMem_support_iff.mp hr,sub_zero]

#print axioms original_genuine_odd_all_physical_slices31
#print axioms original_moved_all_physical_slices31
#print axioms actual_normalized_odd_primitive_same_slice31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
