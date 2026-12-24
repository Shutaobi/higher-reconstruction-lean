import HigherReconstruction.PaperJoins.Sec031AllPositiveNativeOriginalComponentsHaveRealGroundDegreeBound
import HigherReconstruction.PaperJoins.Sec031OriginalAllCFOnMixedGroundAsActualFiniteEvenGridVector
import HigherReconstruction.PaperJoins.Sec031OriginalWholeMixedPairSharpDegreeAndGridContinuation
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Retune one fixed original exterior word along arbitrary affine
integral period functions. The polynomial is generated from the
actual all-labelled-graph, same chosen palette, invariant CF row.
No hypothesis about the odd row or about a residual polynomial. -/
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
open NativeLaurentRead31
open MvPolynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
universe u
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {K : Type} [Field K] [LinearOrder K] {m : ℕ}

omit [CharZero k] in
private theorem genuineScalarAffinePolynomial31
    (f : (Fin m → ℤ) → k) (h : f ∈ truePeriodAffine31 k k m) :
    ∃ p : MvPolynomial (Fin m) k, p.totalDegree≤1 ∧
      ∀ b : Fin m→ℤ, f b = eval (fun i => (b i:k)/2) p := by
  obtain ⟨c,l,e⟩ := h
  let p : MvPolynomial (Fin m) k := C c + ∑ i : Fin m, MvPolynomial.X i*C (l i)
  have d : (∑ i : Fin m, MvPolynomial.X i*C (l i) : MvPolynomial (Fin m) k).totalDegree≤1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_X,totalDegree_C,Nat.add_zero])
  refine ⟨p,(totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) d),?_⟩
  intro b
  rw [e]
  simp only [p,smul_eq_mul,map_add,map_sum,map_mul,eval_C,eval_X]

private def exteriorTemplate31 {S : Type} (w : nativeTaggedWord31 S m) : List (S×ℤ) :=
  w.map (fun a => (a.1,0))

private def exteriorTemplateSlot31 {S : Type} (w : nativeTaggedWord31 S m) (i : Fin (exteriorTemplate31 w).length) :
    S×((Fin m→ℤ)→ℤ) :=
  w.get ⟨i.val,by simpa [exteriorTemplate31] using i.isLt⟩

/-- A full positive original CF component on an actual affine-tagged
ground word. Each exterior coefficient has the sharp graph derivative
budget (2(n−1)+ground arity) after passing through the SAME half-grid
and actual Clifford normalization, including negative periods. -/
theorem actualPositiveNormalizedAffineWordPolynomial31 (o : Weight.Labels I)
    (P : Palette k I) (A : Star.Analytic K k) {n : ℕ} (X : Fin n→Weight.Key I) (hn : 0<n)
    (w : nativeTaggedWord31 P.S m) (hw : nativeAdmissiblePeriodWord31 k w) (a : P.S) :
    ∃ p : MvPolynomial (Fin m) k,p.totalDegree≤2*(n-1)+w.length ∧
      ∀ b : Fin m→ℤ, normalReadClifford31 P.g
        (physicalOddCF31 A o P (List.ofFn X)) (nativeEvaluatePeriodWord31 w b) a =
        eval (fun i => (b i:k)/2) p := by
  classical
  let w₀ := exteriorTemplate31 w
  let r : ℤ := ∑ i,(X i).r
  obtain ⟨p₀,hp₀,read₀⟩ := original_all_positive_invariant_component_ground_polynomial31 (K:=K)
    o P A X hn w₀ (a,r)
  have haff (i : Fin w₀.length) :
      (fun b : Fin m→ℤ => ((exteriorTemplateSlot31 w i).2 b:k)/2) ∈
        truePeriodAffine31 k k m := hw _ (List.get_mem _ _)
  choose q hq using fun i => genuineScalarAffinePolynomial31 _ (haff i)
  let p := degreeOneSubst31 p₀ q
  have hp : p.totalDegree≤2*(n-1)+w.length := by
    have hd := (degreeOneSubst_bound31 p₀ q (fun i => (hq i).1)).trans hp₀
    simpa [p,w₀,exteriorTemplate31] using hd
  refine ⟨p,hp,?_⟩
  intro b
  let w₁ := nativeEvaluatePeriodWord31 w b
  have len : w₀.length = w₁.length := by simp [w₀,w₁,exteriorTemplate31,nativeEvaluatePeriodWord31]
  let e : Fin w₀.length ≃ Fin w₁.length :=
    ⟨Fin.cast len,Fin.cast len.symm,fun _=>by apply Fin.ext; rfl,fun _=>by apply Fin.ext; rfl⟩
  have tag (i : Fin w₀.length) : (w₁.get (e i)).1 = (w₀.get i).1 := by
    simp [w₁,w₀,e,exteriorTemplate31,nativeEvaluatePeriodWord31]
  have charge (i : Fin w₀.length) : (w₁.get (e i)).2 = (exteriorTemplateSlot31 w i).2 b := by
    simp [w₁,w₀,e,exteriorTemplateSlot31,nativeEvaluatePeriodWord31]
  let p₁ := rename e p₀
  have deg₁ : p₁.totalDegree ≤ 2*((List.ofFn X).length-1)+w₁.length := by
    have hh := (totalDegree_rename_le e p₀).trans hp₀
    simpa only [p₁,List.length_ofFn,len] using hh
  have read₁ (t : Fin w₁.length→ℤ) :
      Unsuspend.component A o P (List.ofFn X) (List.ofFn fun i=>((w₁.get i).1,t i))
        (a,r+∑ i,t i)=eval (fun i=>(t i:k)) p₁ := by
    have same : (List.ofFn fun i : Fin w₀.length=>((w₀.get i).1,t (e i))) =
        (List.ofFn fun i : Fin w₁.length=>((w₁.get i).1,t i)) := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using len)
      intro i h₀ h₁
      have hh := tag ⟨i,by simpa only [List.length_ofFn] using h₀⟩
      rw [List.getElem_ofFn,List.getElem_ofFn]
      change ((w₀.get ⟨i,_⟩).1,t (e ⟨i,_⟩)) =
        ((w₁.get ⟨i,_⟩).1,t ⟨i,_⟩)
      exact Prod.ext hh.symm rfl
    have sumEq : (∑ i : Fin w₀.length,t (e i))=∑ i,t i :=
      Fintype.sum_equiv e _ _ (fun _=>rfl)
    have hh := read₀ (fun i=>t (e i))
    rw [same,sumEq] at hh
    dsimp only [p₁]
    rw [eval_rename]
    exact hh
  have odd := genuine_CF_raw_coefficient_on_every_actual_half_grid31 A o P (List.ofFn X) w₁
    (a,r) p₁ deg₁ read₁
  have singleTag : ∀ z∈(physicalOddCF31 A o P (List.ofFn X) w₁).support,
      z.2=2*r+(w₁.map Prod.snd).sum := by
    intro z hz
    have h := original_odd_all_physical_exact_Fourier_tag31 A o P hn X w₁ z hz
    simpa only [r,add_comm] using h
  have forgetTag := original_forget_reads_only_live_tag31
    (physicalOddCF31 A o P (List.ofFn X) w₁) a (2*r+(w₁.map Prod.snd).sum) singleTag
  have sameg : (fun v:P.S=>P.g v+1)=(fun v=>(P.size v:ℤ)) := by
    funext v
    simp [Palette.g]
  change normalReadClifford31 P.g (physicalOddCF31 A o P (List.ofFn X)) w₁ a = _
  rw [normalReadClifford31,sameg,Finsupp.smul_apply,forgetTag]
  change koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true
     (fun v:P.S=>(P.size v:ℤ)) w₁) *
      physicalOddCF31 A o P (List.ofFn X) w₁ (a,2*r+(w₁.map Prod.snd).sum) = _
  have signOne : koszulSign k (HigherReconstruction.Characteristic.Unfold.cross true
      (fun v:P.S=>(P.size v:ℤ)) w₁)*Weight.χ k (HigherReconstruction.Characteristic.Unfold.cross true
      (fun v:P.S=>(P.size v:ℤ)) w₁)=1 := Weight.sign_square _
  rw [odd,← mul_assoc,signOne,one_mul]
  dsimp only [p₁,p]
  rw [eval_rename]
  rw [degreeOneSubst_eval31]
  have same : (fun i : Fin w₀.length => ((w₁.get (e i)).2:k)/2) =
      fun i => eval (fun j => (b j:k)/2) (q i) := by
    funext i
    rw [charge]
    exact (hq i).2 b
  exact congrArg (fun t => eval t p₀) same

#print axioms actualPositiveNormalizedAffineWordPolynomial31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
