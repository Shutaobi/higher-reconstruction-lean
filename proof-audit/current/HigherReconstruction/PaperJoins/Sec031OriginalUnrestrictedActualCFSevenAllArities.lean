import HigherReconstruction.PaperJoins.Sec031ActualOriginalAllSourceBlocksQTwoPolynomial
import HigherReconstruction.PaperJoins.Sec031OriginalFullMixedCF7DetectedByTwoIndependentRawPolynomials

/-! Original unsuspended CF(7) at ALL source/ground arities,
all integer Laurent labels, both signs of every Fourier power.
The genuine component polynomial proof and same actual cut
normalization supply the two whole residual polynomial rows.
Only the original even CF A.5 input remains; no hypothesis
affirming a mixed equation, a bounded residual or a global support. -/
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
variable {K : Type} [Field K] [LinearOrder K] {m n : ℕ}

theorem actualOriginalWholePostPolynomial31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (X : Fin n→Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    ∃ d,halfCoeffBound31 d (fun b=>normalReadClifford31 P.g
      (actual_odd_post_seven31 A o P X) (nativeEvaluatePeriodWord31 w b)) := by
  let U := physicalOddCF31 A o P
  let B (a b : List (Weight.Key I)) :=
    Unsuspend.Q₂ (wt true P.g) (Grid.index a) (Grid.index b) (U a) (U b)
  -- Use the established exact signed-subset decomposition, rather than
  -- independently expanding the permutation/shuffle normalization.
  have shuf : Grid.Sym.orderedFaces (P:=P) X B =
      ∑ s : Finset (Fin n), Flow.koszul (fun i=>Grid.atom k (X i)) s •
        B (Grid.sublist X s) (Grid.sublist X sᶜ) :=
    (Grid.Sym.signed_sum k X B).symm
  let F (s : Finset (Fin n)) (b : Fin m→ℤ) :=
    Flow.koszul (fun i=>Grid.atom k (X i)) s •
      normalReadClifford31 P.g (B (Grid.sublist X s) (Grid.sublist X sᶜ))
        (nativeEvaluatePeriodWord31 w b)
  have same (b : Fin m→ℤ) :
      normalReadClifford31 P.g (actual_odd_post_seven31 A o P X) (nativeEvaluatePeriodWord31 w b) =
      (2:k)⁻¹ • ∑ s : Finset (Fin n),F s b := by
    change normalReadClifford31 P.g ((2:k)⁻¹ • Grid.Sym.orderedFaces X B)
      (nativeEvaluatePeriodWord31 w b)=_
    rw [shuf,normalReadSmul11,normalReadFinsetSum31]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [normalReadSmul11]
  have hF (s : Finset (Fin n)) : ∃ d,halfCoeffBound31 d (F s) := by
    let J := Grid.sublist X s
    let L := Grid.sublist X sᶜ
    exact ⟨2*(J.length+L.length)+w.length+1,halfBoundScale31
      (actualOriginalTwoBlocksQTwoPolynomial31 A o P J L w hw) _⟩
  obtain ⟨d,hd⟩ := halfBoundFiniteSumExists31 Finset.univ F hF
  refine ⟨d,?_⟩
  rw [funext same]
  exact halfBoundScale31 hd (2:k)⁻¹

theorem actualOriginalWholePrePolynomial31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (X : Fin n→Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    ∃ d,halfCoeffBound31 d (fun b=>normalReadClifford31 P.g
      (Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X)
      (nativeEvaluatePeriodWord31 w b)) := by
  let R := Grid.CFSource.B o k
  let U := physicalOddCF31 A o P
  let F (p : Ordered n) (t : Weight.Key I) (b : Fin m→ℤ) :=
    R (X p.val.1) (X p.val.2) t • normalReadClifford31 P.g
      (U (t::Grid.sublist X (mark p)ᶜ)) (nativeEvaluatePeriodWord31 w b)
  let G (p : Ordered n) (b : Fin m→ℤ) :=
    Weight.χ k (Stokes.exponent X p) • ∑ t∈Unsuspend.support R (X p.val.1) (X p.val.2),F p t b
  have same (b : Fin m→ℤ) :
      normalReadClifford31 P.g (Unsuspend.pre U R X) (nativeEvaluatePeriodWord31 w b) =
      ∑ p : Ordered n,G p b := by
    rw [Unsuspend.pre,normalReadFinsetSum31]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [G]
    rw [normalReadSmul11,normalReadFinsetSum31]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [normalReadSmul11]
  have hG (p : Ordered n) : ∃ d,halfCoeffBound31 d (G p) := by
    have hF (t : Weight.Key I) : ∃ d,halfCoeffBound31 d (F p t) := by
      let J := t::Grid.sublist X (mark p)ᶜ
      exact ⟨2*J.length+w.length,halfBoundScale31
        (actualOriginalAllBlockNormalizedBound31 A o P J w hw) _⟩
    obtain ⟨d,hd⟩ := halfBoundFiniteSumExists31 (Unsuspend.support R (X p.val.1) (X p.val.2)) (F p) hF
    exact ⟨d,halfBoundScale31 hd _⟩
  obtain ⟨d,hd⟩ := halfBoundFiniteSumExists31 Finset.univ G hG
  refine ⟨d,?_⟩
  change halfCoeffBound31 d (fun b=>normalReadClifford31 P.g (Unsuspend.pre U R X)
    (nativeEvaluatePeriodWord31 w b))
  rw [funext same]
  exact hd

theorem actualOriginalCF7EveryMixedGroundWordAllArities31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (cf : Unsuspend.PropositionA5 A o P)
    (hn : 0<n) (X : Fin n→Weight.Key I) (x : Fin m→P.S) (b : Fin m→ℤ) :
    actual_odd_post_seven31 A o P X (List.ofFn fun i=>(x i,b i)) =
      Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X (List.ofFn fun i=>(x i,b i)) := by
  let w : nativeTaggedWord31 P.S m := List.ofFn (fun i : Fin m => (x i,fun t : Fin m→ℤ=>t i))
  have hw : nativeAdmissiblePeriodWord31 k w := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact true_period_affine_ground_coordinate31 i
  have ev (v : Fin m→ℤ) : nativeEvaluatePeriodWord31 w v=List.ofFn fun i=>(x i,v i) := by
    simp [nativeEvaluatePeriodWord31,w,List.map_ofFn,Function.comp_def]
  obtain ⟨d,hp⟩ := actualOriginalWholePostPolynomial31 A o P X w hw
  obtain ⟨e,hq⟩ := actualOriginalWholePrePolynomial31 A o P X w hw
  apply original_entire_CF7_at_mixed_words_from_two_polynomial_rows31 A o P cf hn X x
  · intro a
    obtain ⟨p,_,read⟩ := hp a
    exact ⟨p,fun v=>by simpa only [ev] using read v⟩
  · intro a
    obtain ⟨p,_,read⟩ := hq a
    exact ⟨p,fun v=>by simpa only [ev] using read v⟩

/-- All literal lists of original PBW Fourier monomials, as printed
in CF7. This is the full actual unsuspended law, not a special
coordinate grid or a selected coefficient. -/
theorem actualOriginalUnrestrictedCF7Law31 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (cf : Unsuspend.PropositionA5 A o P)
    (hn : 0<n) (X : Fin n→Weight.Key I) (w : List (E P)) :
    actual_odd_post_seven31 A o P X w =
      Unsuspend.pre (physicalOddCF31 A o P) (Grid.CFSource.B o k) X w := by
  let x : Fin w.length→P.S := fun i=>(w.get i).1
  let b : Fin w.length→ℤ := fun i=>(w.get i).2
  have e : List.ofFn (fun i=>(x i,b i))=w := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn]; rfl
  simpa only [e] using actualOriginalCF7EveryMixedGroundWordAllArities31 A o P cf hn X x b

#print axioms actualOriginalWholePostPolynomial31
#print axioms actualOriginalWholePrePolynomial31
#print axioms actualOriginalCF7EveryMixedGroundWordAllArities31
#print axioms actualOriginalUnrestrictedCF7Law31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
