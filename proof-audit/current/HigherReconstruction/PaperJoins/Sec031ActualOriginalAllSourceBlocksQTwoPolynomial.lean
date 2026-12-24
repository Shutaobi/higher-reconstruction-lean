import HigherReconstruction.PaperJoins.Sec031ActualHalfCoeffFiniteVectorCalculus
import HigherReconstruction.PaperJoins.Sec031ActualAllPositiveNormalizedMixedWordAffinePolynomialFromOriginalGraphs
import HigherReconstruction.PaperJoins.Sec031OriginalOddEmptySourceIsFullCliffordProduct
import HigherReconstruction.PaperJoins.Sec031OriginalAllPositiveFourierAndGradeSupplyPrimitiveCuts
import HigherReconstruction.HHAngularCFSeven

/-! Direct all-source closure ingredient. Every actual block, empty
or positive, has a polynomial normalized Finsupp read. Apply to
the literal actual two-block brace; the inner common support is
derived from its own genuine polynomial reads. All signs are those
of the already verified whole ordinary-brace normalization. -/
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
open MvPolynomial
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000


variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] [LinearOrder K] {m : ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem ofFnActualSourceList31 (J : List (Weight.Key I)) :
    List.ofFn J.get = J := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn]; rfl

/-- The charge is computed from this exact source list. This avoids
any ambiguity in the integer sum when transporting source tuple length. -/
def actualOriginalBlockCharge31 (J : List (Weight.Key I)) : ℤ :=
  ∑ i : Fin J.length,(J.get i).r

theorem actualOriginalBlockRates31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (J : List (Weight.Key I)) :
    NativeCutRates31 P.g (Grid.index J) (actualOriginalBlockCharge31 J)
      (physicalOddCF31 A o P J) := by
  by_cases hJ : J=[]
  · subst J
    have zero : actualOriginalBlockCharge31 ([] : List (Weight.Key I))=0 := by
      simp [actualOriginalBlockCharge31]
    rw [zero,actual_empty_clifford_whole31]
    change NativeCutRates31 P.g 1 0 (actualOrdinaryOddProduct31 P)
    exact original_clifford_multiplication_actual_cut_rates31 P
  · let X : Fin J.length→Weight.Key I := J.get
    have e : List.ofFn X=J := ofFnActualSourceList31 J
    have pos : 0<J.length := List.length_pos_iff.mpr hJ
    have h := original_all_positive_odd_native_cut_rates31 (K := K) A o P pos X
    rw [e] at h
    exact h

/-- Same original block U_J. Empty source is exactly the actual
uncharged Clifford product, not a user-supplied field law. Positive
source uses the actual labelled graph invariant average. -/
theorem actualOriginalAllBlockNormalizedBound31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (J : List (Weight.Key I))
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    halfCoeffBound31 (2*J.length+w.length) (fun b=>normalReadClifford31 P.g
      (physicalOddCF31 A o P J) (nativeEvaluatePeriodWord31 w b)) := by
  by_cases hJ : J=[]
  · subst J
    intro a
    let c := unchargedOriginalPBWProduct31 P (w.map Prod.fst) a
    refine ⟨MvPolynomial.C c,by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _,?_⟩
    intro b
    change normalReadClifford31 P.g (physicalOddCF31 A o P []) (nativeEvaluatePeriodWord31 w b) a =
      MvPolynomial.eval (fun i : Fin m => (b i:k)/2) (MvPolynomial.C c)
    rw [MvPolynomial.eval_C,actual_empty_clifford_whole31]
    change normalReadClifford31 P.g (actualOrdinaryOddProduct31 P) (nativeEvaluatePeriodWord31 w b) a = c
    rw [genuine_original_mu_reduced_on_every_word31]
    simp [c,nativeEvaluatePeriodWord31,List.map_map,Function.comp_def]
  · let X : Fin J.length→Weight.Key I := J.get
    have e : List.ofFn X=J := ofFnActualSourceList31 J
    have pos : 0<J.length := List.length_pos_iff.mpr hJ
    have h : halfCoeffBound31 (2*(J.length-1)+w.length) (fun b=>normalReadClifford31 P.g
        (physicalOddCF31 A o P (List.ofFn X)) (nativeEvaluatePeriodWord31 w b)) :=
      actualPositiveNormalizedAffineWordPolynomial31 (K := K) o P A X pos w hw
    rw [e] at h
    exact halfBoundMono31 h (by omega)

/-- Both outer and inner input periods may vary. For any original
cut, the outer merged slot is exactly marked by
2*innerSourceCharge+sum(inner ground powers); this function is affine.
No fixed output Fourier support is assumed; the true normalized
inner coefficient family supplies its own finite common exterior support. -/
theorem actualOriginalTwoBlocksBracePolynomial31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (X Y : List (Weight.Key I))
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    halfCoeffBound31 (2*(X.length+Y.length)+w.length+1) (fun b=>normalReadClifford31 P.g
      (Unsuspend.ordinaryBrace (wt true P.g) (Grid.index Y)
        (physicalOddCF31 A o P X) (physicalOddCF31 A o P Y))
      (nativeEvaluatePeriodWord31 w b)) := by
  let F := physicalOddCF31 A o P X
  let H := physicalOddCF31 A o P Y
  let q := Grid.index Y
  let c := actualOriginalBlockCharge31 Y
  have rates : NativeCutRates31 P.g q c H := actualOriginalBlockRates31 A o P Y
  change halfCoeffBound31 (2*(X.length+Y.length)+w.length+1) (fun b=>normalReadClifford31 P.g
    (Unsuspend.ordinaryBrace (wt true P.g) q F H) (nativeEvaluatePeriodWord31 w b))
  have same (b : Fin m→ℤ) := actualAnnotatedBraceRead11 P q c F H rates w b
  rw [funext same]
  apply halfBoundList31
  rintro ⟨l,M,r⟩ hc
  have e := cuts_eq hc
  have fine : nativeAdmissiblePeriodWord31 k l ∧
      nativeAdmissiblePeriodWord31 k M ∧ nativeAdmissiblePeriodWord31 k r := by
    rw [← e] at hw
    exact ⟨fun a ha=>hw a (by simp [ha]),fun a ha=>hw a (by simp [ha]),
      fun a ha=>hw a (by simp [ha])⟩
  have len : l.length+M.length+r.length=w.length := by
    simpa only [List.length_append,Nat.add_assoc] using congrArg List.length e
  let inner (b : Fin m→ℤ) := normalReadClifford31 P.g H (nativeEvaluatePeriodWord31 M b)
  let outer (v : P.S) (b : Fin m→ℤ) := normalReadClifford31 P.g F
    (nativeEvaluatePeriodWord31 (l++(v,mergedCharge11 M c)::r) b)
  have hi : halfCoeffBound31 (2*Y.length+M.length) inner :=
    actualOriginalAllBlockNormalizedBound31 A o P Y M fine.2.1
  have ho (v : P.S) : halfCoeffBound31 (2*X.length+l.length+1+r.length) (outer v) := by
    apply halfBoundMono31 (actualOriginalAllBlockNormalizedBound31 A o P X _
      (mergedWordAdmissible11 l M r v c fine.1 fine.2.1 fine.2.2))
    simp only [List.length_append,List.length_cons]
    omega
  exact halfBoundMono31 (halfBoundScale31 (halfBoundNested31 inner outer hi ho) _) (by omega)

/-- Both directions in the original actual Q₂, with identical
source-dependent signs as the printed CF7 ordinary convention. -/
theorem actualOriginalTwoBlocksQTwoPolynomial31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (X Y : List (Weight.Key I))
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    halfCoeffBound31 (2*(X.length+Y.length)+w.length+1) (fun b=>normalReadClifford31 P.g
      (Unsuspend.Q₂ (wt true P.g) (Grid.index X) (Grid.index Y)
        (physicalOddCF31 A o P X) (physicalOddCF31 A o P Y))
      (nativeEvaluatePeriodWord31 w b)) := by
  let p := Grid.index X
  let q := Grid.index Y
  let F := physicalOddCF31 A o P X
  let H := physicalOddCF31 A o P Y
  have e₁ := actualOriginalTwoBlocksBracePolynomial31 A o P X Y w hw
  have e₂ := actualOriginalTwoBlocksBracePolynomial31 A o P Y X w hw
  rw [Nat.add_comm Y.length X.length] at e₂
  have E : (fun b : Fin m→ℤ => normalReadClifford31 P.g
      (Unsuspend.Q₂ (wt true P.g) p q F H) (nativeEvaluatePeriodWord31 w b)) =
    (fun b=>koszulSign k p •
      (normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) q F H)
        (nativeEvaluatePeriodWord31 w b) -
      koszulSign k (p*q) • normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) p H F)
        (nativeEvaluatePeriodWord31 w b))) := by
    funext b
    rw [Unsuspend.Q₂,normalReadSmul11,Unsuspend.gersten,normalReadSub11,normalReadSmul11]
  change halfCoeffBound31 _ (fun b=>normalReadClifford31 P.g
    (Unsuspend.Q₂ (wt true P.g) p q F H) (nativeEvaluatePeriodWord31 w b))
  rw [E]
  exact halfBoundScale31 (halfBoundSub31 e₁ (halfBoundScale31 e₂ (koszulSign k (p*q)))) (koszulSign k p)

#print axioms actualOriginalBlockRates31
#print axioms actualOriginalAllBlockNormalizedBound31
#print axioms actualOriginalTwoBlocksBracePolynomial31
#print axioms actualOriginalTwoBlocksQTwoPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
