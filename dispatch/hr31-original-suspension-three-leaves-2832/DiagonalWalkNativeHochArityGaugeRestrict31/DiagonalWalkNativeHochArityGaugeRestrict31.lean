import HigherReconstruction.DiagonalWalkNativeHochArityGaugeLinear31
import HigherReconstruction.DiagonalWalkActualCochainRestriction31

/-! The comparison between native and textbook suspended signs keeps
the literal full Hochschild restriction. No independent comparison
map on cohomology is stipulated. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {A : L.Embedding M}
variable {r : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000

theorem nativeHochActualArityGauge_restrict31 (q : Total A) (f : multilinearTerms31 M r) :
    nativeHochActualArityGauge31 L r (actualWalkPull31 q r f)=
      actualWalkPull31 q r (nativeHochActualArityGauge31 M r f) := by
  apply Subtype.ext
  funext x y w
  let n := w.deg+r
  let e : (w.map A).deg+r=n := by rw [deg_map]
  let j := r-(nativeHochWalkLength31 w : ℤ)
  let F := actualWalkPull31 q r f
  let G := nativeHochActualArityGauge31 M r f
  let P := actualWalkPull31 q r G
  apply (q x y n).injective
  change A.push x y n (rawCoeff31 (nativeHochActualArityGauge31 L r F).val w rfl) =
    A.push x y n (rawCoeff31 P.val w rfl)
  calc
    _ = A.push x y n (twist j (rawCoeff31 F.val w rfl)) :=
      congrArg (A.push x y n) (nativeHochActualArityGauge_read31 F w rfl)
    _ = twist j (rawCoeff31 f.val (w.map A) e) :=
      (twist_map (A.push x y n) j _).trans (congrArg (twist j) (rawPull31_fits q f.val w rfl))
    _ = rawCoeff31 G.val (w.map A) e := by
      have h := nativeHochActualArityGauge_read31 f (w.map A) e
      change rawCoeff31 G.val (w.map A) e =
        twist (r-(nativeHochWalkLength31 (w.map A) : ℤ)) (rawCoeff31 f.val (w.map A) e) at h
      rw [nativeHochWalkLength_map31] at h
      exact h.symm
    _ = _ := (rawPull31_fits q G.val w rfl).symm

#print axioms nativeHochActualArityGauge_restrict31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
