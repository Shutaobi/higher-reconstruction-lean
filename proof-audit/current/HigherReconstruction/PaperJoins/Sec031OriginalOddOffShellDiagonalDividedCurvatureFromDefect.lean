import HigherReconstruction.PaperJoins.Sec031OriginalCompletedOddCFSevenDefectDetectedByAllNativeSourceAtoms
import HigherReconstruction.OddRoofVertexLimit
noncomputable section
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

/-- Genuine odd binary bracket on degree-one arrays, as a bilinear map.
Unlike Vertex.binary, this uses the odd Clifford grading. -/
def nativeFixedMCBinary31 (P:Palette k I) := bracketL (wt true P.g) 1 1 (k:=k)

omit [CharZero k] in
theorem nativeFixedMCBinaryAt31 (a b:Arrays P) :
    nativeFixedMCBinary31 P a b=br P .fixed 1 1 a b := bracketL_eval _ _ _ _ _

def nativeFixedDividedPointCoefficient31 (F:ℕ→Module.End k (Arrays P))
    (T:Series P W) (x:LP k I) (n:ℕ) : Arrays P := F n (Vertex.divRow T x n)

/-- The target signed subsets are counted on the actual physical operator F_i, and
the source pair goes through F_(n-1), not F_n. This law is valid off shell. -/
theorem nativeFixedOrderedPointDefect31 (F:ℕ→Module.End k (Arrays P)) (T:Series P W)
    (o:Weight.Labels I) (x:LP k I) (n:ℕ)
    (H:actualCompletedFixedDefect31 F T o (fun _:Fin n=>(1:ℤ)) (fun _=>x)=0) :
    dAt P .fixed 1 (F n (Vertex.plain T x n)) + (2:k)⁻¹ •
      (∑i∈range (n+1),(n.choose i:k) • br P .fixed 1 1
        (F i (Vertex.plain T x i)) (F (n-i) (Vertex.plain T x (n-i)))) =
      F (n-1) ((n.choose 2:k) • Vertex.withPair T o x (n-2)) := by
  classical
  let p:Fin n→ℤ:=fun _=>1
  let a:Fin n→Letter k I:=fun _=>(1,x)
  let B (i:ℕ):=F i (Vertex.plain T x i)
  have degs (s:Finset (Fin n)):Probe.output p s=1:=by simp [Probe.output,p]
  have post (s:Finset (Fin n)):
      koszul a s • actualLiftedFixedPostBlock31 F T p (fun _=>x) s=
      br P .fixed 1 1 (B s.card) (B (n-s.card)) := by
    change koszul (fun _:Fin n=>(1,x)) s • (Weight.χ k (Probe.output p s-1) •
      br P .fixed (Probe.output p s) (Probe.output p sᶜ)
        (F s.card (T.U (PolyComparison.Flow.part (fun _:Fin n=>(1,x)) s)))
        (F (sᶜ).card (T.U (PolyComparison.Flow.part (fun _:Fin n=>(1,x)) sᶜ))))=_
    rw [Vertex.equal_sign,one_smul,degs s,degs sᶜ,Vertex.selected,Vertex.selected,Vertex.complement]
    simp [Weight.χ,B,Vertex.plain]
  have pre : (∑s:Finset (Fin n),koszul a s • T.incoming o
      (PolyComparison.Flow.part a s) (PolyComparison.Flow.part a sᶜ))=
      (n.choose 2:k) • Vertex.withPair T o x (n-2) := by
    dsimp only [a]
    simp only [Vertex.equal_sign,one_smul,Vertex.selected,Vertex.complement,Vertex.pair_term]
    rw [Vertex.choose_pair,Nat.cast_smul_eq_nsmul]
  have h:=sub_eq_zero.mp H
  change dAt P .fixed (Probe.output p univ) (F n (T.U (List.ofFn a)))+
      (2:k)⁻¹ • (∑s:Finset (Fin n),koszul a s • actualLiftedFixedPostBlock31 F T p (fun _=>x) s)=
      F (n-1) (∑s:Finset (Fin n),koszul a s • T.incoming o
        (PolyComparison.Flow.part a s) (PolyComparison.Flow.part a sᶜ)) at h
  rw [pre,Finset.sum_congr rfl (fun s _=>post s),degs,Vertex.binom n (fun i=>
    br P .fixed 1 1 (B i) (B (n-i)))] at h
  simpa only [a,List.ofFn_const,Vertex.plain,B] using h

/-- Every divided Taylor coefficient of the original odd curvature is a finite
diagonal bracket sum. The input residual is exactly the mathematical one,
with the 1/2 coming from the two indistinguishable source slots. -/
theorem nativeFixedDividedPointDefect31 (F:ℕ→Module.End k (Arrays P)) (T:Series P W)
    (o:Weight.Labels I) (x:LP k I) (hx:x∈Weight.Pos k I W 1) (n:ℕ)
    (H:actualCompletedFixedDefect31 F T o (fun _:Fin n=>(1:ℤ)) (fun _=>x)=0) :
    dAt P .fixed 1 (nativeFixedDividedPointCoefficient31 F T x n)+
      (2:k)⁻¹ • (∑i∈range (n+1),nativeFixedMCBinary31 P
        (nativeFixedDividedPointCoefficient31 F T x i)
        (nativeFixedDividedPointCoefficient31 F T x (n-i))) =
      F (n-1) (if 2 ≤ n then Vertex.markedRow T o x (n-2) else 0) := by
  classical
  let kfac (m:ℕ):k:=(m.factorial:k)⁻¹
  have div (m:ℕ) : nativeFixedDividedPointCoefficient31 F T x m =
      kfac m • F m (Vertex.plain T x m) := by
    rw [nativeFixedDividedPointCoefficient31,Vertex.divRow,map_smul]
  have term (i:ℕ) (hi:i≤n):
      kfac n • (n.choose i:k) • br P .fixed 1 1
        (F i (Vertex.plain T x i)) (F (n-i) (Vertex.plain T x (n-i))) =
      nativeFixedMCBinary31 P (nativeFixedDividedPointCoefficient31 F T x i)
        (nativeFixedDividedPointCoefficient31 F T x (n-i)) := by
    rw [div,div,←nativeFixedMCBinaryAt31,smul_smul,show kfac n*(n.choose i:k)=
      kfac i*kfac (n-i) from Vertex.factorial k hi,map_smul,map_smul,LinearMap.smul_apply,
      smul_smul,mul_comm]
  have h:=congrArg (fun v:Arrays P=>kfac n • v) (nativeFixedOrderedPointDefect31 F T o x n H)
  dsimp only at h
  rw [smul_add,smul_comm (kfac n) ((2:k)⁻¹),Finset.smul_sum,←map_smul (F (n-1)) (kfac n) ((n.choose 2:k) • Vertex.withPair T o x (n-2)),
    show kfac n • (n.choose 2:k) • Vertex.withPair T o x (n-2)=
      (if 2 ≤ n then Vertex.markedRow T o x (n-2) else 0) from Vertex.weighted_source T o hx n] at h
  rw [div,map_smul]
  rw [Finset.sum_congr rfl (fun i hi=>term i (Nat.le_of_lt_succ (mem_range.mp hi)))] at h
  exact h

#print axioms nativeFixedOrderedPointDefect31
#print axioms nativeFixedDividedPointDefect31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
