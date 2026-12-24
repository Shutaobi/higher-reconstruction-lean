import HigherReconstruction.PaperJoins.Sec031OriginalPositiveOddNativeCFAsOneParametrizedPBWPolynomialVector
import HigherReconstruction.PaperJoins.Sec031ActualOddCoefficientWords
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
variable {K : Type} [Field K] [LinearOrder K]

open HigherReconstruction.HHBarMap
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open PolyComparison PolyComparison.Flow






section nativeParam
variable {J S T : Type}

def halfActualParameters31 (b : J→ℤ) : J→k := fun j=>(b j:k)/2

/-- Labels and integral Fourier indices at each boundary position are explicit.
Only the coordinates of the ground *word*, not any graph operation, are data.
The polynomial just records how that index depends on the freely varying
original input periods (halved field convention). -/
structure originalPeriodSlot31 (k J S : Type) [Field k] where
  label : S
  period : (J→ℤ)→ℤ
  poly : MvPolynomial J k
  eval_half : ∀b,MvPolynomial.eval (halfActualParameters31 b) poly=(period b:k)/2

def originalPeriodWordAt31 (w : List (originalPeriodSlot31 k J S)) (b:J→ℤ) : List (S×ℤ) :=
  w.map (fun a=>(a.label,a.period b))

omit [CharZero k] in
private theorem original_period_word_labels31 (w : List (originalPeriodSlot31 k J S)) (b:J→ℤ) :
    (originalPeriodWordAt31 w b).map Prod.fst=w.map originalPeriodSlot31.label := by
  simp [originalPeriodWordAt31,List.map_map,Function.comp_def]

omit [CharZero k] in
private theorem original_slot_sum_div31 (w:List (originalPeriodSlot31 k J S)) (b:J→ℤ) :
    MvPolynomial.eval (halfActualParameters31 b) (w.map originalPeriodSlot31.poly).sum =
      (((w.map fun a=>a.period b).sum:ℤ):k)/2 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons,List.sum_cons,map_add,a.eval_half,ih,Int.cast_add,add_div]

/-- The exact original Fourier law at the one merged slot βY+2r',
not an optimization by continuation from integer or parity samples. -/
def originalMergedPeriodSlot31 (Y : List (originalPeriodSlot31 k J S)) (r:ℤ) (v:S) :
    originalPeriodSlot31 k J S where
  label := v
  period := fun b=>(Y.map fun a=>a.period b).sum+2*r
  poly := (Y.map originalPeriodSlot31.poly).sum+MvPolynomial.C (r:k)
  eval_half := by
    intro b
    rw [map_add,MvPolynomial.eval_C,original_slot_sum_div31,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring

def originalCoordinatePeriodSlot31 (i:J) (x:S) : originalPeriodSlot31 k J S where
  label := x
  period := fun b=>b i
  poly := MvPolynomial.X i
  eval_half := by intro b; simp [halfActualParameters31]

/-- True for every source list, not just M or U₁. -/
theorem original_row_in_parameterized_polynomial_family31
    (A : Star.Analytic K k) (o : Weight.Labels I) (P : Palette k I) (X : List (Weight.Key I))
    (w : List (originalPeriodSlot31 k J P.S)) :
    actualPolynomialPBWFamily31 k (fun b=>normalReadClifford31 P.g (physicalOddCF31 A o P X)
        (originalPeriodWordAt31 w b)) := by
  classical
  induction X using List.ofFnRec with
  | h n X =>
    by_cases e:n=0
    · subst n
      have mu : physicalOddCF31 A o P []=actualOrdinaryOddProduct31 P := actual_empty_clifford_whole31 A o P
      simp only [List.ofFn_zero,mu]
      let h:=unchargedOriginalPBWProduct31 P (w.map originalPeriodSlot31.label)
      refine ⟨physicalPBWCoefficientChange31 (MvPolynomial.C : k→+*MvPolynomial J k) h,?_⟩
      intro b
      change normalReadClifford31 P.g (actualOrdinaryOddProduct31 P) (originalPeriodWordAt31 w b)=_
      rw [genuine_original_mu_reduced_on_every_word31,original_period_word_labels31]
      change h=_
      ext a
      simp only [physicalPBWCoefficientChange_at31,MvPolynomial.eval_C]
    · have pos : 0<n:=Nat.pos_of_ne_zero e
      induction w using List.ofFnRec with
      | h m v =>
        have regular:=actual_positive_odd_row_regular_on_all_polynomial_period_families31 (K:=K) A o P pos X
          (fun i=>(v i).label) (fun i=>(v i).period) (fun i=>(v i).poly) (fun b i=>(v i).eval_half b)
        simpa only [originalPeriodWordAt31,List.map_ofFn] using regular

/-- All finite signed combinations of these full PBW-vector families
are again single finite PBW-vector polynomials. -/
def physicalPolynomialFamilySpace31 (k J S : Type) [Field k] :
    Submodule k ((J→ℤ)→(S→₀k)) where
  carrier := {f|actualPolynomialPBWFamily31 k f}
  zero_mem' := by
    change actualPolynomialPBWFamily31 k (0 : (J→ℤ)→(S→₀k))
    refine ⟨(0 : S→₀ MvPolynomial J k),?_⟩
    intro b
    change (0 : S→₀k)=physicalPBWCoefficientChange31 (MvPolynomial.eval (fun i : J => (b i:k)/2)) (0 : S→₀ MvPolynomial J k)
    exact (map_zero _).symm
  add_mem' := by
    rintro f g ⟨F,hF⟩ ⟨G,hG⟩
    refine ⟨F+G,?_⟩
    intro b
    change f b+g b=_
    rw [hF,hG,map_add]
  smul_mem' := by
    rintro c f ⟨F,hF⟩
    change actualPolynomialPBWFamily31 k (c • f)
    refine ⟨(MvPolynomial.C c : MvPolynomial J k) • F,?_⟩
    intro b
    change c • f b=_
    rw [hF b,physicalPBWCoefficientChange_smul31,MvPolynomial.eval_C]

omit [CharZero k] in
theorem true_original_cut_of_regular_PBW_families31 (h:(J→ℤ)→(S→₀k)) (f:S→(J→ℤ)→(T→₀k))
    (h0:actualPolynomialPBWFamily31 k h) (f0:∀s,actualPolynomialPBWFamily31 k (f s)) :
    actualPolynomialPBWFamily31 k (fun b=>Finsupp.linearCombination k (fun s=>f s b) (h b)) := by
  classical
  obtain ⟨H,hH⟩:=h0
  choose G hG using f0
  refine ⟨Finsupp.linearCombination (MvPolynomial J k) G H,?_⟩
  intro b
  rw [physical_BPW_nested_cut_evaluation31,← hH]
  exact congrArg (fun v:S→(T→₀k)=>Finsupp.linearCombination k v (h b))
    (funext fun s=>hG s b)

#print axioms original_row_in_parameterized_polynomial_family31
#print axioms true_original_cut_of_regular_PBW_families31
end nativeParam
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
