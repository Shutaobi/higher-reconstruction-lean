import HigherReconstruction.HRMarkedCFActualArcCrossSpend31
import HigherReconstruction.HHAngularCFInterchange

/-! Two distinct live original edges have odd total degree. The target
interchange and both genuine debit pair terms account for the single
odd crossing; an illegal second Euler dual at the same source is
excluded by the actual stock. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open OrderingSign
open scoped Classical
variable {I : Type} {b m : ℕ}

def cfActualArcShared31 (a f : Arc b m) (r t : Option I) : ℤ :=
  if a.2=f.2 then axisDegree r*axisDegree t else 0

theorem cfActualArcPairInterchange31 (a f : Arc b m) (r t : Option I)
    (h : (if (Sum.inl a.1 : Vertex b m)=.inl f.1 then (1-axisDegree r)*(1-axisDegree t) else 0)=0) :
    cfActualArcDebitPair31 a f r t + cfActualArcDebitPair31 f a t r +
      cfActualArcShared31 a f r t = 1 := by
  have h1 := scored_interchange a.2 f.2 (axisDegree r) (axisDegree t)
  have h2 := scored_interchange (Sum.inl a.1 : Vertex b m) (.inl f.1)
    (1-axisDegree r) (1-axisDegree t)
  rw [h,sub_zero] at h2
  have h3 := scored_mixed a.2 (.inl f.1) (axisDegree r) (1-axisDegree t)
  have h4 := scored_mixed f.2 (.inl a.1) (axisDegree t) (1-axisDegree r)
  unfold scored at h1 h2 h3 h4
  unfold cfActualArcDebitPair31 cfActualArcDebitAt31 cfActualArcShared31
  linear_combination h1+h2+h3+h4

variable [DecidableEq I]

theorem cfActualArcNoDualCollision31 (a f : Arc b m) (r t : Option I)
    (s : Axis b I → ℕ) (hs : Small s) (live : 0<remaining s (a.1,r) (f.1,t)) :
    (if (Sum.inl a.1 : Vertex b m)=.inl f.1 then (1-axisDegree r)*(1-axisDegree t) else 0)=0 := by
  by_cases hf : (Sum.inl a.1 : Vertex b m)=.inl f.1
  · rw [if_pos hf]
    cases r with
    | some i => simp [axisDegree]
    | none =>
      cases t with
      | some i => simp [axisDegree]
      | none =>
        have he : f.1=a.1 := (Sum.inl.inj hf).symm
        have hsmall := hs a.1
        rw [he,remaining,if_pos rfl] at live
        omega
  · exact if_neg hf

#print axioms cfActualArcPairInterchange31
#print axioms cfActualArcNoDualCollision31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
