import HigherReconstruction.PaperJoins.Sec031OriginalAllActualCutBracketsStayInCombinedFourierFibre
import HigherReconstruction.PaperJoins.Sec031OriginalAllLaurentSourceCFSevenOnDoubledWords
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






omit [Fintype I] [DecidableEq I] in
private theorem original_split_periods31 {n : ℕ} (X : Fin n→Weight.Key I)
    (s : Finset (Fin n)) : ((Grid.sublist X s).map Weight.Key.r).sum =
         ∑i∈s,(X i).r := by
  rw [Grid.sublist,List.map_map,Probe.order_sum]
  rfl

/-- Both literal CF7 sides preserve the *same* numerical period,
including the actual ordered shuffle 1/2 and the actual bilateral input bracket.
No assumption of CF7 (even or odd) is used. -/
theorem original_CF7_both_sides_have_identical_exact_Fourier_support31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (X : Fin n→Weight.Key I) :
    originalFourierShifted31 (∑i,(X i).r) (actual_odd_post_seven31 A o P X) ∧
    originalFourierShifted31 (∑i,(X i).r)
      (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X) := by
  classical
  let U := physicalOddCF31 A o P
  let B (a b : List (Weight.Key I)) := Unsuspend.Q₂ (wt true P.g) (Grid.index a) (Grid.index b) (U a) (U b)
  constructor
  · intro w
    let D := originalFourierFibre31 k P.S ((w.map Prod.snd).sum+2*(∑i,(X i).r))
    have shuf : Grid.Sym.orderedFaces (P:=P) X B =
        ∑ s : Finset (Fin n), Flow.koszul (fun i=>Grid.atom k (X i)) s • B (Grid.sublist X s) (Grid.sublist X sᶜ) :=
       (Grid.Sym.signed_sum k X B).symm
    change ((2:k)⁻¹ • Grid.Sym.orderedFaces (P:=P) X B) w ∈ D
    rw [shuf,Pi.smul_apply,Finset.sum_apply]
    apply D.smul_mem
    apply D.sum_mem
    intro s _
    apply D.smul_mem
    have h := original_actual_two_blocks_full_QTwo_on_one_Fourier_shift31
      A o P (Grid.sublist X s) (Grid.sublist X sᶜ) w
    simpa only [original_split_periods31,Finset.sum_add_sum_compl] using h
  · intro w
    let D := originalFourierFibre31 k P.S ((w.map Prod.snd).sum+2*(∑i,(X i).r))
    rw [Unsuspend.pre,Finset.sum_apply]
    apply D.sum_mem
    intro p _
    rw [Pi.smul_apply,Finset.sum_apply]
    apply D.smul_mem
    apply D.sum_mem
    intro t ht
    apply D.smul_mem
    have source := Unsuspend.source_period o (X p.val.1) (X p.val.2) t ht
    have split : t.r+((Grid.sublist X (mark p)ᶜ).map Weight.Key.r).sum=∑i,(X i).r := by
      rw [source,original_split_periods31]
      calc
        _=(∑i∈mark p,(X i).r)+∑i∈(mark p)ᶜ,(X i).r := by
          simp only [mark,Finset.sum_pair p.property.ne]
        _=_ := Finset.sum_add_sum_compl _ _
    have h := original_odd_all_rows_including_empty_have_same_Fourier_shift31 A o P
      (t::Grid.sublist X (mark p)ᶜ) w
    simpa only [List.map_cons,List.sum_cons,split] using h

/-- Full exterior coefficient of a finite vector with a known common
Fourier tag. This does not claim injectivity of arbitrary forget. -/
private theorem faithful_original_fibre_read31 {F S : Type} [Field F]
    (v : S×ℤ →₀F) (a : S) (tag : ℤ)
    (tags : ∀ x∈v.support,x.2=tag) :
    HigherReconstruction.Characteristic.Unfold.forget v a=v (a,tag) := by
  classical
  let embed := Finsupp.lmapDomain F F (fun b : S => (b,tag))
  have whole : embed (HigherReconstruction.Characteristic.Unfold.forget v)=v := by
    conv_lhs => rw [←Finsupp.sum_single v,map_finsuppSum,map_finsuppSum]
    conv_rhs => rw [←Finsupp.sum_single v]
    apply Finsupp.sum_congr
    rintro ⟨b,t⟩ h
    have ht : t=tag := tags _ h
    rw [forget_single]
    change Finsupp.mapDomain (fun b:S=>(b,tag)) (Finsupp.single b _) = _
    rw [Finsupp.mapDomain_single,ht]
  have eval (v : S→₀F) : embed v (a,tag)=v a := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add,Finsupp.add_apply,hv,hw]
    | single b r =>
      change Finsupp.mapDomain (fun b:S=>(b,tag)) (Finsupp.single b r) (a,tag)=_
      rw [Finsupp.mapDomain_single]
      by_cases e : b=a
      · subst b; simp
      · have ne : (b,tag)≠(a,tag) := fun h=>e (congrArg Prod.fst h)
        simp only [Finsupp.single_apply,if_neg ne,if_neg e]
  exact (eval _).symm.trans (congrArg (fun q : S×ℤ→₀ F => q (a,tag)) whole)

/-- Normalized equality on the SAME actual word suffices. Unlike restriction to
doubled words, normalization does not forget any coefficient on this exact fibre. -/
theorem original_CF7_full_iff_normalized_at_same_actual_word31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I)
    {n : ℕ} (X : Fin n→Weight.Key I) (w : List (E P)) :
    actual_odd_post_seven31 A o P X w=Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X w ↔
    normalReadClifford31 P.g (actual_odd_post_seven31 A o P X) w=
      normalReadClifford31 P.g (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X) w := by
  classical
  let F:=actual_odd_post_seven31 A o P X
  let G:=Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X
  let tag:ℤ := (w.map Prod.snd).sum+2*(∑i,(X i).r)
  let e:ℤ := HigherReconstruction.Characteristic.Unfold.cross true (fun s=>P.g s+1) w
  constructor
  · exact fun h=>congrArg (fun v=>koszulSign k e • HigherReconstruction.Characteristic.Unfold.forget v) h
  · intro he
    change koszulSign k e • HigherReconstruction.Characteristic.Unfold.forget (F w) =
       koszulSign k e • HigherReconstruction.Characteristic.Unfold.forget (G w) at he
    have ee := congrArg (fun v:P.S→₀k=>koszulSign k e • v) he
    have forgetEq : HigherReconstruction.Characteristic.Unfold.forget (F w)=HigherReconstruction.Characteristic.Unfold.forget (G w) := by
      have ss : koszulSign k e * koszulSign k e = 1 := Weight.sign_square _
      simpa only [smul_smul,ss,one_smul] using ee
    obtain ⟨ft,gt⟩ := original_CF7_both_sides_have_identical_exact_Fourier_support31 A o P X
    change F w=G w
    ext a
    by_cases same:a.2=tag
    · have ftag (z:E P) (hz:z∈(F w).support) : z.2=tag := by
        by_contra ne
        exact Finsupp.mem_support_iff.mp hz (ft w z ne)
      have gtag (z:E P) (hz:z∈(G w).support) : z.2=tag := by
        by_contra ne
        exact Finsupp.mem_support_iff.mp hz (gt w z ne)
      have e1:=faithful_original_fibre_read31 (F w) a.1 tag ftag
      have e2:=faithful_original_fibre_read31 (G w) a.1 tag gtag
      have eqv : (a.1,tag)=a := Prod.ext rfl same.symm
      rw [eqv] at e1 e2
      exact e1.symm.trans ((congrArg (fun v:P.S→₀k=>v a.1) forgetEq).trans e2)
    · exact (ft w a same).trans (gt w a same).symm

#print axioms original_CF7_both_sides_have_identical_exact_Fourier_support31
#print axioms original_CF7_full_iff_normalized_at_same_actual_word31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
