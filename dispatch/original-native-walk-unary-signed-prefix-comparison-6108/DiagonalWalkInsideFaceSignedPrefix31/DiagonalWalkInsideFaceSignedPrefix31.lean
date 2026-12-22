import HigherReconstruction.DiagonalWalkRecursion

/-! Two literal unary faces at the same arrow and tail cancel
when the two tested prefix degrees and the selected differentiated
coefficient read match. No other face is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z d : S} {p r s n : ℤ}

private theorem inside_signedPrefix_signPair31 {B : Type v} [AddCommGroup B]
    (l t : ℤ) (b : B) :
    -twist l (twist t b) + twist (t+1) (-twist l b) = 0 := by
  rw [twist_succ t]
  by_cases hl : l % 2 = 0 <;> by_cases ht : t % 2 = 0 <;> simp [twist,hl,ht]

theorem inside_signedPrefix_cancel31 (f : TermsAt L r) (g : TermsAt L s)
    (V W : Table.Walk L y z) (a : (L.hom d y).X p) (U : Table.Walk L x d) (t : ℤ)
    (e : V.deg+s=W.deg+r) (h : V.deg+(p-1+U.deg)+s+1=n)
    (hread :
      Slot g V U (p:=p+1) (n:=n) (by omega) ((L.hom d y).d p a) =
        twist t (Slot f W U (p:=p+1) (n:=n) (by omega) ((L.hom d y).d p a))) :
    inside (p:=p) (n:=n) g V a U h +
      twist (t+1) (inside (p:=p) (n:=n) f W a U (by omega)) = 0 := by
  let b : (L.hom x z).X n := Slot f W U (p:=p+1) (by omega) ((L.hom d y).d p a)
  have hv : inside (p:=p) (n:=n) g V a U h = -twist (W.deg+r) (twist t b) :=
    congrArg₂ (fun i (a : (L.hom x z).X n) => -twist i a) e hread
  have hw : W.deg+(p-1+U.deg)+r+1=n := by omega
  have hf : inside (p:=p) (n:=n) f W a U hw = -twist (W.deg+r) b := rfl
  rw [hv,hf]
  exact inside_signedPrefix_signPair31 (W.deg+r) t b

#print axioms inside_signedPrefix_cancel31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
