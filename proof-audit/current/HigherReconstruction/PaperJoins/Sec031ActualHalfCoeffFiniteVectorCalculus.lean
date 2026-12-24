import HigherReconstruction.PaperJoins.Sec031OriginalWholeMixedPairSharpDegreeAndGridContinuation
import HigherReconstruction.PaperJoins.Sec031TrueOriginalUniformPBWSupportOnAllLaurentRows

/-! Finite polynomial calculus on the original normalized Finsupp
coefficients; no new graph premise. Derived common finite support
from an existing actual d-grid theorem. Shared by two-source and
arbitrary-source full CF7. -/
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

section Finite
variable {k S : Type} [Field k] {m : ℕ}

theorem halfBoundMono31 {d e : ℕ} {F : (Fin m→ℤ)→(S→₀ k)}
    (h : halfCoeffBound31 d F) (he : d≤e) : halfCoeffBound31 e F := by
  intro a
  obtain ⟨p,hp,read⟩ := h a
  exact ⟨p,hp.trans he,read⟩

theorem halfBoundZero31 (d : ℕ) : halfCoeffBound31 d (fun _ : Fin m→ℤ => (0 : S→₀ k)) := by
  intro a
  exact ⟨0,by simp,by intro b; simp⟩

theorem halfBoundFinsetSum31 {d : ℕ} {T : Type} (J : Finset T)
    (F : T→(Fin m→ℤ)→(S→₀k)) (h : ∀a∈J,halfCoeffBound31 d (F a)) :
    halfCoeffBound31 d (fun b=>∑ i∈J,F i b) := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (halfBoundZero31 (k:=k) (S:=S) (m:=m) d)
  | insert a J ha ih =>
    simp only [Finset.sum_insert ha]
    exact halfBoundAdd31 (h a (by simp)) (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

variable [CharZero k]

/- The canonical real integer grid of the same half-coordinate law is
F(2a), not a replacement of F by an arbitrary even lift. Its finite
support covers every integral half-coordinate parameter, including odd. -/
theorem halfBoundCommonSupport31 {d : ℕ} {F : (Fin m→ℤ)→(S→₀k)}
    (h : halfCoeffBound31 d F) :
    ∃ J : Finset S,∀ b,(F b).support⊆J := by
  classical
  let H (v : Fin m→ℤ) := F (fun i=>2*v i)
  let J := original_grid_universal_support31 d H
  refine ⟨J,?_⟩
  intro b
  have e : F b=original_grid_vector_extension31 d H (fun i=>(b i:k)/2) := by
    ext a
    obtain ⟨p,hp,read⟩ := h a
    rw [read b]
    symm
    apply original_grid_vector_extension_reads_true_polynomial31 d H _ a p
      (fun i=>(degreeOf_le_totalDegree p i).trans hp)
    intro v
    change F (fun i=>2*((v i).val:ℤ)) a=_
    rw [read]
    have assign : (fun i : Fin m => (((2*((v i).val:ℤ):ℤ):k)/2)) =
        fun i => ((v i).val:k) := by
      funext i
      apply (div_eq_iff (by norm_num : (2:k)≠0)).2
      push_cast
      ring
    exact congrArg (fun u => eval u p) assign
  rw [e]
  exact original_grid_vector_fixed_support31 d H _

/- Outer actual uncharged Clifford coefficient vector is fixed for each
inserted exterior label. Only the actual variable inner coefficient is
polynomial; finite support is derived, never supposed. -/
theorem halfBoundFixedOuterCombination31 {d : ℕ} (F : (Fin m→ℤ)→(S→₀k))
    (G : S→(S→₀k)) (hF : halfCoeffBound31 d F) :
    halfCoeffBound31 d (fun b=>Finsupp.linearCombination k G (F b)) := by
  classical
  obtain ⟨T,hT⟩ := halfBoundCommonSupport31 hF
  intro a
  choose p hp using hF
  refine ⟨∑ v∈T,p v*C (G v a),?_ ,?_⟩
  · apply totalDegree_finsetSum_le
    intro v _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,Nat.add_zero]; exact (hp v).1)
  intro b
  change (Finsupp.linearCombination k G (F b)) a=eval _ _
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finset_sum_apply,map_sum]
  have read (v) : eval (fun i=>(b i:k)/2) (p v)=F b v := ((hp v).2 b).symm
  simp only [Finsupp.smul_apply,smul_eq_mul,map_mul,eval_C,read]
  apply Finset.sum_subset (hT b)
  intro v _ hn
  rw [Finsupp.notMem_support_iff.mp hn,zero_mul]

/- Dually the actual inner Clifford output is fixed, and only the
outer graph coefficient is polynomial. The finite sum uses that
genuine vector's support exactly. -/
omit [CharZero k] in
theorem halfBoundFixedInnerCombination31 {d : ℕ} (Z : S→₀k)
    (G : S→(Fin m→ℤ)→(S→₀k)) (hG : ∀v,halfCoeffBound31 d (G v)) :
    halfCoeffBound31 d (fun b=>Finsupp.linearCombination k (fun v=>G v b) Z) := by
  classical
  intro a
  choose p hp using fun v => hG v a
  refine ⟨∑ v∈Z.support,C (Z v)*p v,?_ ,?_⟩
  · apply totalDegree_finsetSum_le
    intro v _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact (hp v).1)
  intro b
  change (Finsupp.linearCombination k (fun v=>G v b) Z) a=eval _ _
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finset_sum_apply,map_sum]
  have read (v) : eval (fun i=>(b i:k)/2) (p v)=G v b a := ((hp v).2 b).symm
  simp only [Finsupp.smul_apply,smul_eq_mul,map_mul,eval_C,read]

/- The actual variable inserted PBW vector has finite common support,
proved from its own coefficient polynomial certificate. Both factors
may vary in the Laurent periods. This extends the affine outer/inner
(1,1) lemma to all graph arities without adding any support premise. -/
theorem halfBoundNested31 {d e : ℕ} (F : (Fin m→ℤ)→(S→₀ k))
    (G : S→(Fin m→ℤ)→(S→₀ k)) (hF : halfCoeffBound31 d F)
    (hG : ∀ v,halfCoeffBound31 e (G v)) :
    halfCoeffBound31 (d+e) (fun b=>Finsupp.linearCombination k (fun v=>G v b) (F b)) := by
  classical
  obtain ⟨T,hT⟩ := halfBoundCommonSupport31 hF
  intro a
  choose p hp using hF
  choose q hq using fun v : S => hG v a
  refine ⟨∑ v∈T,p v*q v,?_ ,?_⟩
  · apply totalDegree_finsetSum_le
    intro v _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp v).1 (hq v).1)
  intro b
  change (Finsupp.linearCombination k (fun v=>G v b) (F b)) a =
      MvPolynomial.eval (fun i => (b i:k)/2) (∑ v∈T,p v*q v)
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finset_sum_apply,map_sum]
  have rp (v : S) : MvPolynomial.eval (fun i => (b i:k)/2) (p v)=F b v :=
    ((hp v).2 b).symm
  have rq (v : S) : MvPolynomial.eval (fun i => (b i:k)/2) (q v)=G v b a :=
    ((hq v).2 b).symm
  simp only [Finsupp.smul_apply,smul_eq_mul,map_mul,rp,rq]
  apply Finset.sum_subset (hT b)
  intro v _ hn
  rw [Finsupp.notMem_support_iff.mp hn,zero_mul]

/- Finite sum of actual coefficient families with individual finite
bounds. The single chosen bound needs no a priori source-length law. -/
omit [CharZero k] in
theorem halfBoundFiniteSumExists31 {T : Type} (J : Finset T)
    (F : T→(Fin m→ℤ)→(S→₀ k)) (h : ∀t,∃ d,halfCoeffBound31 d (F t)) :
    ∃ d,halfCoeffBound31 d (fun b=>∑ t∈J,F t b) := by
  classical
  choose d he using h
  refine ⟨J.sup d,halfBoundFinsetSum31 J F ?_⟩
  intro t ht
  exact halfBoundMono31 (he t) (Finset.le_sup ht)

end Finite
section Actual
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
omit [CharZero k] in
theorem normalReadFinsetSum31 {T : Type} (P : Palette k I) (J : Finset T)
    (f : T→Arrays P) (w : List (E P)) :
    normalReadClifford31 P.g (∑ j∈J,f j) w =
      ∑ j∈J,normalReadClifford31 P.g (f j) w := by
  simp only [normalReadClifford31,Finset.sum_apply,map_sum,Finset.smul_sum]

end Actual
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
