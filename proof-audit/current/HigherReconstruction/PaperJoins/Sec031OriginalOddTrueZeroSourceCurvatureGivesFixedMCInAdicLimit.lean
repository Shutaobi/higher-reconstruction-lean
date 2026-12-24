import HigherReconstruction.PaperJoins.Sec031OriginalOddOffShellDiagonalDividedCurvatureFromDefect
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.OddRoof.Taylor.Prism HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof
open HigherReconstruction.OddRoof.DiscChart
open PolyComparison PolyComparison.Flow Finset
open scoped Classical BigOperators
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable {P : Palette k I} {W : ℕ}

def trueFixedConvolutionDegree31 (P:Palette k I) (B:ℕ→Arrays P) (n:ℕ) :=
  ∑i∈range (n+1),nativeFixedMCBinary31 P (B i) (B (n-i))

/-- Paper-independent finite-square/triangle identity; no physical cochains or
reducible filtration terms occur while Lean elaborates the combinatorics. -/
private theorem abstractBilinearSquareRemainder31
    {R X Y : Type} [Field R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
    (L:X→ₗ[R] X→ₗ[R] Y) (S:Submodule R Y) (B:ℕ→X) (m:ℕ)
    (rate : ∀ (i j : ℕ), m ≤ (i + j) → L (B i) (B j) ∈ S) :
    L (∑i∈range m,B i) (∑j∈range m,B j)-
        (∑n∈range m,∑i∈range (n+1), L (B i) (B (n-i)))∈S := by
  classical
  have square : L (∑i∈range m,B i) (∑j∈range m,B j)=
      ∑i∈range m, ∑j∈range m, L (B i) (B j) := by
    rw [map_sum L,LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ => map_sum (L (B i)) _ _)
  rw [square,triangle (fun i j=>L (B i) (B j)) m,←Finset.sum_sub_distrib]
  apply S.sum_mem
  intro i _
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono (Nat.sub_le m i))]
  apply S.sum_mem
  intro j hj
  have outside := (Finset.mem_sdiff.mp hj).2
  simp only [Finset.mem_range] at outside
  exact rate i j (by omega)

private theorem abstractBilinearPerturb31
    {R X Y : Type} [Field R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
    (L:X→ₗ[R] X→ₗ[R] Y) (S:Submodule R Y) (v z:X)
    (a:L (v-z) v∈S) (b:L z (v-z)∈S) :
    L v v-L z z∈S := by
  have he:L (v-z) v+L z (v-z)=L v v-L z z := by
    rw [map_sub L,LinearMap.sub_apply,map_sub]; abel
  rw [←he]
  exact S.add_mem a b

omit [CharZero k] in
/-- All side and integral degrees are explicit. In particular no inference
from definitional equality of large reducible submodules is attempted. -/
private theorem nativeFixedBracketToWeight31 {f g:Arrays P} {i j t:ℤ}
    (hi:f∈tail P .fixed (W:ℤ) i 1) (hj:g∈tail P .fixed (W:ℤ) j 1) (ht : t ≤ (i + j)) :
    nativeFixedMCBinary31 P f g∈tail P .fixed (W:ℤ) t 2 := by
  rw [nativeFixedMCBinaryAt31]
  exact (tail_mono P (j:=.fixed) (M:=(W:ℤ)) (p:=2) (s:=i+j) (r:=t) ht)
    (tail_bracket P (j:=.fixed) (M:=(W:ℤ)) (p:=1) (q:=1) (s:=i) (b:=j) (f:=f) (t:=g) hi hj)

omit [CharZero k] in
private theorem fixedSquareRemainder31 (B:ℕ→Arrays P)
    (hb:∀i:ℕ,B i∈tail P .fixed (W:ℤ) (i:ℤ) 1) (m:ℕ) :
    nativeFixedMCBinary31 P (∑i∈range m,B i) (∑j∈range m,B j)-
      ∑i∈range m,trueFixedConvolutionDegree31 P B i∈tail P .fixed (W:ℤ) (m:ℤ) 2 := by
  apply abstractBilinearSquareRemainder31 (R:=k) (X:=Arrays P) (Y:=Arrays P) (nativeFixedMCBinary31 P)
    (tail P .fixed (W:ℤ) (m:ℤ) 2) B m
  intro i j hij
  exact nativeFixedBracketToWeight31 (P:=P) (W:=W) (f:=B i) (g:=B j)
    (i:=(i:ℤ)) (j:=(j:ℤ)) (t:=(m:ℤ)) (hb i) (hb j) (by omega)

omit [CharZero k] in
private theorem fixedMCPerturb31 {v z:Arrays P} {r:ℤ} (hv:v∈Pos P .fixed (W:ℤ) 1)
    (hz:z∈Pos P .fixed (W:ℤ) 1) (hd:v-z∈tail P .fixed (W:ℤ) r 1) :
    nativeFixedMCBinary31 P v v-nativeFixedMCBinary31 P z z∈tail P .fixed (W:ℤ) r 2 :=
  abstractBilinearPerturb31 (R:=k) (X:=Arrays P) (Y:=Arrays P) (nativeFixedMCBinary31 P) (tail P .fixed (W:ℤ) r 2) v z
    (nativeFixedBracketToWeight31 (P:=P) (W:=W) (f:=v-z) (g:=v)
      (i:=r) (j:=1) (t:=r) hd hv (show r ≤ r + 1 by omega))
    (nativeFixedBracketToWeight31 (P:=P) (W:=W) (f:=z) (g:=v-z)
      (i:=1) (j:=r) (t:=r) hz hd (show r ≤ 1 + r by omega))

/-- Evaluating a genuine fixed Taylor family on an arbitrary original source MC
vertex gives a genuine MC element, not just an element whose restriction is MC.
Every curvature term belongs to all positive tails; separatedness finishes. -/
theorem originalFixedTaylorTakesArbitraryPointBySeparatedCurvature31
    (F:ℕ→Module.End k (Arrays P)) (T:Series P W) (o:Weight.Labels I)
    (x:LP k I) (hx:Weight.Point o W x) (z:Arrays P) (hz:z∈Pos P .fixed (W:ℤ) 1)
    (rate:∀i:ℕ,nativeFixedDividedPointCoefficient31 F T x i∈tail P .fixed (W:ℤ) (i:ℤ) 1)
    (cut:∀m:ℕ,z-∑i∈range (m+1),nativeFixedDividedPointCoefficient31 F T x i
      ∈tail P .fixed (W:ℤ) ((m:ℤ)+1) 1)
    (H:∀n:ℕ,actualCompletedFixedDefect31 F T o (fun _:Fin n=>(1:ℤ)) (fun _=>x)=0) :
    MC P .fixed (W:ℤ) z := by
  classical
  obtain ⟨hpos,hsource⟩:=(Weight.point_iff o _).mp hx
  let B:=nativeFixedDividedPointCoefficient31 F T x
  have marked0 (n:ℕ) : Vertex.markedRow T o x n=0 := by
    have h:=T.slot_zero [] (List.replicate n (1,x)) 2
    rw [List.nil_append] at h
    rw [Vertex.markedRow,hsource,h,smul_zero]
  have each (n:ℕ) : dAt P .fixed 1 (B n)+(2:k)⁻¹ • trueFixedConvolutionDegree31 P B n=0 := by
    have e:=nativeFixedDividedPointDefect31 F T o x hpos n (H n)
    simpa only [marked0,ite_self,map_zero,B,trueFixedConvolutionDegree31] using e
  have partialCurv (m:ℕ) : dAt P .fixed 1 (∑i∈range m,B i)+
      (2:k)⁻¹ • (∑i∈range m,trueFixedConvolutionDegree31 P B i)=0 := by
    rw [map_sum,smul_sum,←sum_add_distrib]
    exact sum_eq_zero (fun i _=>each i)
  refine ⟨hz,separated P (j:=.fixed) (M:=W) (p:=2) ?_⟩
  intro m
  let b:=∑i∈range (m+1),B i
  let c:=∑i∈range (m+1),trueFixedConvolutionDegree31 P B i
  have hcut:z-b∈tail P .fixed (W:ℤ) ((m:ℤ)+1) 1:=cut m
  have hb:b∈Pos P .fixed (W:ℤ) 1 := by
    have e:=(Pos P .fixed (W:ℤ) 1).sub_mem hz (tail_mono P (by omega : (1:ℤ) ≤ (m:ℤ)+1) hcut)
    simpa only [sub_sub_cancel] using e
  have s:nativeFixedMCBinary31 P b b-c∈tail P .fixed (W:ℤ) ((m:ℤ)+1) 2 := by
    simpa only [Nat.cast_succ] using fixedSquareRemainder31 B rate (m+1)
  have e:=(tail P .fixed (W:ℤ) ((m:ℤ)+1) 2).add_mem (fixedMCPerturb31 hz hb hcut) s
  have q:= (tail P .fixed (W:ℤ) ((m:ℤ)+1) 2).add_mem (tail_d P hcut)
     ((tail P .fixed (W:ℤ) ((m:ℤ)+1) 2).smul_mem (2:k)⁻¹
       (show nativeFixedMCBinary31 P z z-c∈_ by simpa only [sub_add_sub_cancel] using e))
  have hcalc : dAt P .fixed 1 (z-b)+(2:k)⁻¹ • (nativeFixedMCBinary31 P z z-c)=
      dAt P .fixed 1 z+(2:k)⁻¹ • nativeFixedMCBinary31 P z z -
        (dAt P .fixed 1 b+(2:k)⁻¹ • c) := by rw [map_sub,smul_sub]; abel
  rw [hcalc,show dAt P .fixed 1 b+(2:k)⁻¹ • c=0 from partialCurv (m+1),sub_zero] at q
  simpa only [curvature,←nativeFixedMCBinaryAt31] using q

#print axioms originalFixedTaylorTakesArbitraryPointBySeparatedCurvature31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
