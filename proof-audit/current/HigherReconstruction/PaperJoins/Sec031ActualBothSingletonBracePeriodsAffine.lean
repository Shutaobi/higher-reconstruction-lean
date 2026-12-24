import HigherReconstruction.PaperJoins.Sec031ActualOddCoefficientWords
import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive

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

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow


section NativeOddBothBraces
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K] {m : ℕ}

private theorem original_tagged_fst31 {S : Type} (w : nativeTaggedWord31 S m) (b : Fin m→ℤ) :
    (nativeEvaluatePeriodWord31 w b).map Prod.fst=w.map Prod.fst := by
  simp [nativeEvaluatePeriodWord31,List.map_map,Function.comp_def]

private def original_merged_period_fn31 {S : Type} (Y : nativeTaggedWord31 S m) (c : ℤ)
    (b : Fin m→ℤ) : ℤ := (Y.map fun a=>a.2 b).sum+2*c

private theorem native_tagged_merge_stays_affine31 {S : Type}
    (l Y r : nativeTaggedWord31 S m) (v : S) (c : ℤ)
    (hl : nativeAdmissiblePeriodWord31 k l) (hY : nativeAdmissiblePeriodWord31 k Y)
    (hr : nativeAdmissiblePeriodWord31 k r) :
    nativeAdmissiblePeriodWord31 k (l++(v,original_merged_period_fn31 Y c)::r) := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact hl z h
  · rcases List.mem_cons.mp h with e|h
    · subst z
      exact true_period_affine_merged_charge31 Y c hY
    · exact hr z h

private def native_ordinary_annotated_cut31 {S : Type} (g : S→ℤ) (q c : ℤ)
    (f h : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ))
    (t : nativeTaggedWord31 S m × nativeTaggedWord31 S m × nativeTaggedWord31 S m)
    (b : Fin m→ℤ) : S →₀ k :=
  koszulSign k (Unsuspend.bullet g q (t.1.map Prod.fst) (t.2.1.map Prod.fst) (t.2.2.map Prod.fst)) •
    Finsupp.linearCombination k (fun v:S => normalReadClifford31 g f
       (nativeEvaluatePeriodWord31 (t.1 ++ (v,original_merged_period_fn31 t.2.1 c)::t.2.2) b))
       (normalReadClifford31 g h (nativeEvaluatePeriodWord31 t.2.1 b))

/- Exact finite list, independent of the integer parameter b. Tagging each
original slot before applying cuts avoids identifying different surviving
boundary supports at different b. -/
omit [CharZero k] in
private theorem native_whole_brace_on_annotated_words31 {S : Type}
    (g : S→ℤ) (q c : ℤ) (f h : HigherReconstruction.OddRoof.Taylor.Co k (S×ℤ))
    (rates : NativeCutRates31 g q c h) (w : nativeTaggedWord31 S m) (b : Fin m→ℤ) :
    normalReadClifford31 g (Unsuspend.ordinaryBrace (wt true g) q f h) (nativeEvaluatePeriodWord31 w b) =
      ((allCuts w).map (fun t=>native_ordinary_annotated_cut31 g q c f h t b)).sum := by
  rw [actual_odd_normalized_whole_ordinary_brace31 g q c f h rates]
  dsimp only [nativeEvaluatePeriodWord31]
  rw [HigherReconstruction.OddRoof.Taylor.cuts_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,Y,r⟩ _
  simp [native_ordinary_annotated_cut31,nativeEvaluatePeriodWord31,List.map_map,Function.comp_def,
    charge,step,original_merged_period_fn31]

omit [CharZero k] in
private theorem native_cut_inherits31 {S : Type} {w l Y r : nativeTaggedWord31 S m}
    (hw : nativeAdmissiblePeriodWord31 k w) (hc : (l,Y,r)∈allCuts w) :
    nativeAdmissiblePeriodWord31 k l ∧ nativeAdmissiblePeriodWord31 k Y ∧
      nativeAdmissiblePeriodWord31 k r := by
  have he := cuts_eq hc
  rw [← he] at hw
  exact ⟨fun a ha=>hw a (by simp [ha]),fun a ha=>hw a (by simp [ha]),fun a ha=>hw a (by simp [ha])⟩

/-- In M∘U the normalized M-evaluation is a *fixed linear map* on
the genuine coefficient vector of U for this cut. In U∘M the coefficient
vector of M is fixed and the normalized evaluations of U are affine,
also when the merged slot has β_i+β_(i+1). These are not assumptions
about either bracket and hold on the actual, same BCL/CF coordinates. -/
theorem original_actual_both_braces_affine_after_normalization31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (j : Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    let U:=physicalOddCF31 A o P [j]
    let M:=actualOrdinaryOddProduct31 P
    let p:=Weight.deg j.s j.r
    (fun b=>normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) p M U)
       (nativeEvaluatePeriodWord31 w b))∈ truePeriodAffine31 k (P.S→₀ k) m ∧
    (fun b=>normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) 1 U M)
       (nativeEvaluatePeriodWord31 w b))∈ truePeriodAffine31 k (P.S→₀ k) m := by
  classical
  let U:=physicalOddCF31 A o P [j]
  let M:=actualOrdinaryOddProduct31 P
  let p:=Weight.deg j.s j.r
  have gU : NativeCutRates31 P.g p j.r U :=
    fun Y z hz=>ordinary_cut_normalizing_rates_of_original_odd_singleton31 A o P j Y z hz
  have gM := original_clifford_multiplication_actual_cut_rates31 P
  have w1 (b : Fin m→ℤ) := native_whole_brace_on_annotated_words31 P.g p j.r M U gU w b
  have w2 (b : Fin m→ℤ) := native_whole_brace_on_annotated_words31 P.g 1 0 U M gM w b
  change ((fun b=>normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) p M U) (nativeEvaluatePeriodWord31 w b))∈truePeriodAffine31 k (P.S→₀ k) m) ∧ ((fun b=>normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) 1 U M) (nativeEvaluatePeriodWord31 w b))∈truePeriodAffine31 k (P.S→₀ k) m)
  constructor
  · simp_rw [w1]
    apply true_period_affine_list31
    rintro ⟨l,Y,r⟩ hc
    obtain ⟨_,good,_⟩ := native_cut_inherits31 hw hc
    let D := Finsupp.linearCombination k (fun v:P.S=>unchargedOriginalPBWProduct31 P
        ((l.map Prod.fst)++v::r.map Prod.fst))
    let sx := koszulSign k (Unsuspend.bullet P.g p (l.map Prod.fst) (Y.map Prod.fst) (r.map Prod.fst))
    have e (b : Fin m→ℤ) : native_ordinary_annotated_cut31 P.g p j.r M U (l,Y,r) b =
       sx • D (normalReadClifford31 P.g U (nativeEvaluatePeriodWord31 Y b)) := by
      dsimp only [native_ordinary_annotated_cut31,M]
      simp_rw [genuine_original_mu_reduced_on_every_word31,original_tagged_fst31]
      simp only [List.map_append,List.map_cons]
      rfl
    rw [funext e]
    exact (truePeriodAffine31 k (P.S→₀ k) m).smul_mem sx
      (true_period_affine_linear31 D _ (genuine_odd_singleton_reduced_on_affine_period_word31 A o P j Y good))
  · simp_rw [w2]
    apply true_period_affine_list31
    rintro ⟨l,Y,r⟩ hc
    obtain ⟨hl,hY,hr⟩ := native_cut_inherits31 hw hc
    let Z := unchargedOriginalPBWProduct31 P (Y.map Prod.fst)
    let sx := koszulSign k (Unsuspend.bullet P.g 1 (l.map Prod.fst) (Y.map Prod.fst) (r.map Prod.fst))
    let G (v : P.S) (b : Fin m→ℤ) := normalReadClifford31 P.g U
        (nativeEvaluatePeriodWord31 (l++(v,original_merged_period_fn31 Y 0)::r) b)
    have eg (v : P.S) : G v∈truePeriodAffine31 k (P.S→₀ k) m :=
      genuine_odd_singleton_reduced_on_affine_period_word31 A o P j _
        (native_tagged_merge_stays_affine31 l Y r v 0 hl hY hr)
    have e (b : Fin m→ℤ) : native_ordinary_annotated_cut31 P.g 1 0 U M (l,Y,r) b =
       sx • Finsupp.linearCombination k (fun v=>G v b) Z := by
      dsimp only [native_ordinary_annotated_cut31,M]
      rw [genuine_original_mu_reduced_on_every_word31,original_tagged_fst31]
    rw [funext e]
    exact (truePeriodAffine31 k (P.S→₀ k) m).smul_mem sx
      (true_period_affine_finsupp_linear_combination31 Z G (fun v _=>eg v))

#print axioms original_actual_both_braces_affine_after_normalization31
end NativeOddBothBraces

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
