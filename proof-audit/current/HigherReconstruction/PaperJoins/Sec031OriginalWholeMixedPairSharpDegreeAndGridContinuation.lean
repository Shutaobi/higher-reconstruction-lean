import HigherReconstruction.PaperJoins.Sec031ActualBothSingletonBracePeriodsAffine
import HigherReconstruction.PaperJoins.Sec031ActualOrdinaryBraceNormalizedOnAllOriginalCuts
import HigherReconstruction.PaperJoins.Sec031ActualOriginalOddFourierTagAllPositive
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Actual source split (1,1). The true singleton Taylor map is already
known to be affine in all Laurent periods. Its two actual ordinary
braces therefore have degree AT MOST TWO after normalization, using a
single fixed finite set of exterior coefficients of the inserted input.
No equality of the higher Q-law is an input. This is one of the genuine
source-two terms; it is not an assertion that this term alone vanishes. -/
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
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000

section Polynomial
variable {k S : Type} [Field k] {m : ℕ}

def halfCoeffBound31 (d : ℕ) (F : (Fin m → ℤ) → (S →₀ k)) : Prop :=
  ∀ a : S, ∃ p : MvPolynomial (Fin m) k, p.totalDegree ≤ d ∧
    ∀ b : Fin m → ℤ, F b a = MvPolynomial.eval (fun i => (b i:k)/2) p

theorem affineHalfCoeff31 {F : (Fin m → ℤ) → (S →₀ k)}
    (h : F ∈ truePeriodAffine31 k (S →₀ k) m) :
    halfCoeffBound31 1 F := by
  obtain ⟨C₀,L,h⟩ := h
  intro a
  let p : MvPolynomial (Fin m) k :=
    C (C₀ a) + ∑ i : Fin m, MvPolynomial.X i * C (L i a)
  have d : (∑ i : Fin m, MvPolynomial.X i * C (L i a) : MvPolynomial (Fin m) k).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X,totalDegree_C,Nat.add_zero]
  have hp : p.totalDegree ≤ 1 := by
    dsimp only [p]
    refine (totalDegree_add _ _).trans (max_le ?_ d)
    rw [totalDegree_C]
    exact Nat.zero_le _
  refine ⟨p,hp,?_⟩
  intro b
  rw [h]
  simp only [Finsupp.add_apply,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,
    p,map_add,map_sum,map_mul,eval_C,eval_X]

/-- An actual affine coefficient vector has finite support independent
of the period. This small special case of the native finite-grid support
uses the already proved exact singleton affine law. -/
theorem affineCommonSupport31 {F : (Fin m → ℤ) → (S →₀ k)}
    (h : F ∈ truePeriodAffine31 k (S →₀ k) m) :
    ∃ T : Finset S, ∀ b, (F b).support ⊆ T := by
  classical
  obtain ⟨C₀,L,h⟩ := h
  let T := C₀.support ∪ Finset.univ.biUnion (fun i : Fin m => (L i).support)
  refine ⟨T,?_⟩
  intro b a ha
  by_contra bad
  have hc : C₀ a=0 := Finsupp.notMem_support_iff.mp (by
    intro he; exact bad (Finset.mem_union_left _ he))
  have hl (i : Fin m) : L i a=0 := Finsupp.notMem_support_iff.mp (by
    intro he
    exact bad (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,he⟩)))
  apply Finsupp.mem_support_iff.mp ha
  rw [h]
  simp only [Finsupp.add_apply,Finsupp.finset_sum_apply,Finsupp.smul_apply,hc,hl,
    smul_zero,Finset.sum_const_zero,add_zero]

/-- Genuine nested Finsupp coefficient product. Outer samples are affine
for each ORIGINAL inserted exterior label; the sum is over a fixed
finite support, not over all possible Fourier labels. -/
theorem affineNestedHalfCoeff31
    (F : (Fin m → ℤ) → (S →₀ k)) (G : S → (Fin m → ℤ) → (S →₀ k))
    (hF : F ∈ truePeriodAffine31 k (S →₀ k) m)
    (hG : ∀ s, G s ∈ truePeriodAffine31 k (S →₀ k) m) :
    halfCoeffBound31 2 (fun b => Finsupp.linearCombination k (fun v => G v b) (F b)) := by
  classical
  obtain ⟨T,hT⟩ := affineCommonSupport31 hF
  intro a
  choose p hp using affineHalfCoeff31 hF
  choose q hq using fun v : S => affineHalfCoeff31 (hG v) a
  refine ⟨∑ v ∈ T,p v*q v,?_ ,?_⟩
  · apply totalDegree_finsetSum_le
    intro v _
    exact (totalDegree_mul _ _).trans (by have x := (hp v).1; have y := (hq v).1; omega)
  intro b
  change (Finsupp.linearCombination k (fun v => G v b) (F b)) a =
    MvPolynomial.eval (fun i => (b i:k)/2) (∑ v ∈ T,p v*q v)
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finset_sum_apply,map_sum]
  have rp (v : S) : MvPolynomial.eval (fun i => (b i:k)/2) (p v)=F b v :=
    ((hp v).2 b).symm
  have rq (v : S) : MvPolynomial.eval (fun i => (b i:k)/2) (q v)=G v b a :=
    ((hq v).2 b).symm
  simp only [Finsupp.smul_apply,smul_eq_mul,map_mul,rp,rq]
  apply Finset.sum_subset (hT b)
  intro v _ hn
  rw [Finsupp.notMem_support_iff.mp hn,zero_mul]

theorem halfBoundScale31 {d : ℕ} {F : (Fin m → ℤ) → (S →₀ k)}
    (h : halfCoeffBound31 d F) (c : k) :
    halfCoeffBound31 d (fun b => c • F b) := by
  intro a
  obtain ⟨p,hp,e⟩ := h a
  refine ⟨C c*p,(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hp),?_⟩
  intro b
  rw [Finsupp.smul_apply,smul_eq_mul,e,map_mul,eval_C]

theorem halfBoundAdd31 {d : ℕ} {F G : (Fin m → ℤ) → (S →₀ k)}
    (hF : halfCoeffBound31 d F) (hG : halfCoeffBound31 d G) :
    halfCoeffBound31 d (fun b => F b + G b) := by
  intro a
  obtain ⟨p,hp,e⟩ := hF a
  obtain ⟨q,hq,f⟩ := hG a
  refine ⟨p+q,(totalDegree_add _ _).trans (max_le hp hq),?_⟩
  intro b
  rw [Finsupp.add_apply,e,f,map_add]

theorem halfBoundSub31 {d : ℕ} {F G : (Fin m → ℤ) → (S →₀ k)}
    (hF : halfCoeffBound31 d F) (hG : halfCoeffBound31 d G) :
    halfCoeffBound31 d (fun b => F b - G b) := by
  intro a
  obtain ⟨p,hp,e⟩ := hF a
  obtain ⟨q,hq,f⟩ := hG a
  refine ⟨p-q,(totalDegree_sub _ _).trans (max_le hp hq),?_⟩
  intro b
  rw [Finsupp.sub_apply,e,f,map_sub]

theorem halfBoundList31 {d : ℕ} {T : Type} (l : List T)
    (F : T → (Fin m → ℤ) → (S →₀ k)) (h : ∀ a ∈ l,halfCoeffBound31 d (F a)) :
    halfCoeffBound31 d (fun b => (l.map fun a => F a b).sum) := by
  induction l with
  | nil => intro a; exact ⟨0,by simp,by intro b; simp⟩
  | cons a l ih =>
    exact halfBoundAdd31 (h a (by simp)) (ih (fun v hv => h v (List.mem_cons_of_mem _ hv)))
end Polynomial

section Actual
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type u} [Field K] [LinearOrder K] {m : ℕ}

def mergedCharge11 {S : Type} (Y : nativeTaggedWord31 S m) (c : ℤ)
    (b : Fin m → ℤ) : ℤ := (Y.map fun a => a.2 b).sum+2*c

theorem mergedWordAdmissible11 {S : Type} (l Y r : nativeTaggedWord31 S m)
    (v : S) (c : ℤ) (hl : nativeAdmissiblePeriodWord31 k l)
    (hY : nativeAdmissiblePeriodWord31 k Y) (hr : nativeAdmissiblePeriodWord31 k r) :
    nativeAdmissiblePeriodWord31 k (l++(v,mergedCharge11 Y c)::r) := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact hl z h
  · rcases List.mem_cons.mp h with e|h
    · subst z
      exact true_period_affine_merged_charge31 Y c hY
    · exact hr z h

def actualAnnotatedCut11 (P : Palette k I) (q c : ℤ)
    (f h : Arrays P) (t : nativeTaggedWord31 P.S m × nativeTaggedWord31 P.S m × nativeTaggedWord31 P.S m)
    (b : Fin m → ℤ) : P.S →₀ k :=
  koszulSign k (Unsuspend.bullet P.g q (t.1.map Prod.fst) (t.2.1.map Prod.fst) (t.2.2.map Prod.fst)) •
    Finsupp.linearCombination k (fun v : P.S => normalReadClifford31 P.g f
      (nativeEvaluatePeriodWord31 (t.1++(v,mergedCharge11 t.2.1 c)::t.2.2) b))
      (normalReadClifford31 P.g h (nativeEvaluatePeriodWord31 t.2.1 b))

omit [CharZero k] in
theorem actualAnnotatedBraceRead11 (P : Palette k I) (q c : ℤ)
    (f h : Arrays P) (rates : NativeCutRates31 P.g q c h)
    (w : nativeTaggedWord31 P.S m) (b : Fin m → ℤ) :
    normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) q f h)
      (nativeEvaluatePeriodWord31 w b) =
      ((allCuts w).map (fun t => actualAnnotatedCut11 P q c f h t b)).sum := by
  rw [actual_odd_normalized_whole_ordinary_brace31 P.g q c f h rates]
  dsimp only [nativeEvaluatePeriodWord31]
  rw [HigherReconstruction.OddRoof.Taylor.cuts_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,Y,r⟩ _
  simp [actualAnnotatedCut11,nativeEvaluatePeriodWord31,List.map_map,Function.comp_def,
    charge,step,mergedCharge11]

/-- Every actual cut of the two singleton Taylor rows has coefficient
degree<=2 after the genuine sign normalization. No chart input beyond
the already proved exact singleton formula; the finite support is actual. -/
theorem actualSingletonSingletonBrace11 (A : Star.Analytic K k)
    (o : Weight.Labels I) (P : Palette k I) (j h : Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) :
    halfCoeffBound31 2 (fun b => normalReadClifford31 P.g
      (Unsuspend.ordinaryBrace (wt true P.g) (Weight.deg h.s h.r)
        (physicalOddCF31 A o P [j]) (physicalOddCF31 A o P [h]))
      (nativeEvaluatePeriodWord31 w b)) := by
  let F := physicalOddCF31 A o P [j]
  let H := physicalOddCF31 A o P [h]
  let q := Weight.deg h.s h.r
  have rates : NativeCutRates31 P.g q h.r H :=
    fun Y z hz => ordinary_cut_normalizing_rates_of_original_odd_singleton31 A o P h Y z hz
  change halfCoeffBound31 2 (fun b => normalReadClifford31 P.g
    (Unsuspend.ordinaryBrace (wt true P.g) q F H) (nativeEvaluatePeriodWord31 w b))
  have eq : (fun b : Fin m→ℤ => normalReadClifford31 P.g
    (Unsuspend.ordinaryBrace (wt true P.g) q F H) (nativeEvaluatePeriodWord31 w b)) =
      (fun b => ((allCuts w).map (fun t => actualAnnotatedCut11 P q h.r F H t b)).sum) := by
    funext b
    exact actualAnnotatedBraceRead11 P q h.r F H rates w b
  rw [eq]
  apply halfBoundList31
  rintro ⟨l,Y,r⟩ hc
  have he := cuts_eq hc
  have fine : nativeAdmissiblePeriodWord31 k l ∧
      nativeAdmissiblePeriodWord31 k Y ∧ nativeAdmissiblePeriodWord31 k r := by
    rw [← he] at hw
    exact ⟨fun a ha=>hw a (by simp [ha]),fun a ha=>hw a (by simp [ha]),
      fun a ha=>hw a (by simp [ha])⟩
  let inner (b : Fin m → ℤ) := normalReadClifford31 P.g H (nativeEvaluatePeriodWord31 Y b)
  let outer (v : P.S) (b : Fin m → ℤ) := normalReadClifford31 P.g F
      (nativeEvaluatePeriodWord31 (l++(v,mergedCharge11 Y h.r)::r) b)
  have hi : inner ∈ truePeriodAffine31 k (P.S→₀ k) m :=
    genuine_odd_singleton_reduced_on_affine_period_word31 A o P h Y fine.2.1
  have ho (v : P.S) : outer v ∈ truePeriodAffine31 k (P.S→₀ k) m :=
    genuine_odd_singleton_reduced_on_affine_period_word31 A o P j _
      (mergedWordAdmissible11 l Y r v h.r fine.1 fine.2.1 fine.2.2)
  exact halfBoundScale31 (affineNestedHalfCoeff31 inner outer hi ho) _

omit [CharZero k] in
theorem normalReadSmul11 (P : Palette k I) (c : k) (f : Arrays P) (w : List (E P)) :
    normalReadClifford31 P.g (c • f) w = c • normalReadClifford31 P.g f w := by
  simp only [normalReadClifford31,Pi.smul_apply,map_smul]
  exact smul_comm _ _ _

omit [CharZero k] in
theorem normalReadSub11 (P : Palette k I) (f h : Arrays P) (w : List (E P)) :
    normalReadClifford31 P.g (f-h) w =
      normalReadClifford31 P.g f w-normalReadClifford31 P.g h w := by
  simp only [normalReadClifford31,Pi.sub_apply,map_sub,smul_sub]

/-- THIS is the complete (1,1) Q₂, both orders of actual singleton
braces, with the actual CF sign convention.  Each original exterior
coefficient is a quadratic polynomial in the half-periods. -/
theorem actualTwoSingletonQTwoPolynomial31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (j h : Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) (a : P.S) :
    ∃ p : MvPolynomial (Fin m) k,p.totalDegree≤2 ∧
      ∀ b : Fin m → ℤ, normalReadClifford31 P.g
        (Unsuspend.Q₂ (wt true P.g) (Weight.deg j.s j.r) (Weight.deg h.s h.r)
          (physicalOddCF31 A o P [j]) (physicalOddCF31 A o P [h]))
        (nativeEvaluatePeriodWord31 w b) a =
        MvPolynomial.eval (fun i => (b i:k)/2) p := by
  let p := Weight.deg j.s j.r
  let q := Weight.deg h.s h.r
  let F := physicalOddCF31 A o P [j]
  let H := physicalOddCF31 A o P [h]
  have e₁ := actualSingletonSingletonBrace11 A o P j h w hw
  have e₂ := actualSingletonSingletonBrace11 A o P h j w hw
  have e := halfBoundScale31 (halfBoundSub31 e₁
    (halfBoundScale31 e₂ (koszulSign k (p*q)))) (koszulSign k p)
  have E : halfCoeffBound31 2 (fun b => normalReadClifford31 P.g
    (Unsuspend.Q₂ (wt true P.g) p q F H) (nativeEvaluatePeriodWord31 w b)) := by
    have same : (fun b : Fin m→ℤ => normalReadClifford31 P.g
      (Unsuspend.Q₂ (wt true P.g) p q F H) (nativeEvaluatePeriodWord31 w b)) =
        (fun b => koszulSign k p •
          (normalReadClifford31 P.g (Unsuspend.ordinaryBrace (wt true P.g) q F H)
            (nativeEvaluatePeriodWord31 w b) -
           koszulSign k (p*q) • normalReadClifford31 P.g
            (Unsuspend.ordinaryBrace (wt true P.g) p H F)
            (nativeEvaluatePeriodWord31 w b))) := by
      funext b
      rw [Unsuspend.Q₂,normalReadSmul11,Unsuspend.gersten,normalReadSub11,normalReadSmul11]
    rw [same]
    exact e
  exact E a

/-- Uniqueness on the actual doubled integer word parameters. If R is
the polynomial computed on the genuine even grid for this (1,1) term,
it must describe every mixed word. This is not a replacement by the
odd extension of an even operator: both sides use the very same Q₂. -/
theorem actualTwoSingletonQTwoContinuation31 (A : Star.Analytic K k) (o : Weight.Labels I)
    (P : Palette k I) (j h : Weight.Key I)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) (a : P.S)
    (R : MvPolynomial (Fin m) k)
    (agree : ∀ n : Fin m → ℕ, normalReadClifford31 P.g
        (Unsuspend.Q₂ (wt true P.g) (Weight.deg j.s j.r) (Weight.deg h.s h.r)
          (physicalOddCF31 A o P [j]) (physicalOddCF31 A o P [h]))
        (nativeEvaluatePeriodWord31 w (fun i => 2*(n i:ℤ))) a =
        MvPolynomial.eval (fun i => (n i:k)) R) :
    ∀ b : Fin m → ℤ, normalReadClifford31 P.g
        (Unsuspend.Q₂ (wt true P.g) (Weight.deg j.s j.r) (Weight.deg h.s h.r)
          (physicalOddCF31 A o P [j]) (physicalOddCF31 A o P [h]))
        (nativeEvaluatePeriodWord31 w b) a =
        MvPolynomial.eval (fun i => (b i:k)/2) R := by
  obtain ⟨p,_,read⟩ := actualTwoSingletonQTwoPolynomial31 A o P j h w hw a
  have equal : p=R := sub_eq_zero.mp (Laurent.nat_grid (p:=p-R) (fun n => by
    have e := read (fun i => 2*(n i:ℤ))
    have vv : (fun i : Fin m => (((2*(n i:ℤ):ℤ):k)/2)) = fun i => (n i:k) := by
      funext i
      apply (div_eq_iff (by norm_num : (2:k)≠0)).2
      push_cast
      ring
    rw [vv] at e
    simp only [Laurent.atZ,map_sub,Int.cast_natCast]
    rw [← e,agree n,sub_self]))
  intro b
  rw [← equal]
  exact read b

#print axioms actualTwoSingletonQTwoPolynomial31
#print axioms actualTwoSingletonQTwoContinuation31
end Actual
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
