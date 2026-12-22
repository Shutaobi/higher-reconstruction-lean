import HigherReconstruction.DiagonalWalkRecursion

/-! A degree-typed comparison of two actual final faces when one
tested prefix value is a suspended signed read of the other.
Only the original final face is used, not a global homotopy. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {J : Type w} {L : Table.{u,v,w} k J}
variable {x y z : J} {p r s n l : ℤ}

private theorem finalFace_atOutputDegree31 (f : TermsAt L r) (V : Table.Walk L y z)
    (a : (L.hom x y).X p) (e : V.deg+r=l)
    (h : V.deg+(p-1+0)+r+1=n) (j : l+p=n) :
    finalFace (n:=n) f V a h = -twist l (L.m j (f V e) a) := by
  subst l
  rfl

private theorem finalFace_signedPrefixPair31 {A : Type v} [AddCommGroup A]
    (l t : ℤ) (a : A) :
    -twist l (twist t a) + twist (t+1) (-twist l a) = 0 := by
  rw [twist_succ t]
  by_cases hl : l % 2 = 0 <;> by_cases ht : t % 2 = 0 <;> simp [twist,hl,ht]

theorem finalFace_signedPrefix_cancel31 (f : TermsAt L r) (g : TermsAt L s)
    (V W : Table.Walk L y z) (a : (L.hom x y).X p) (t : ℤ)
    (e : V.deg+s=W.deg+r) (hread : g V e = twist t (f W rfl))
    (h : V.deg+(p-1+0)+s+1=n) :
    finalFace (n:=n) g V a h + twist (t+1) (finalFace (n:=n) f W a (by omega)) = 0 := by
  let l := W.deg+r
  have hj : l+p=n := by
    change W.deg+r+p=n
    omega
  let M : (L.hom y z).X l →ₗ[k] (L.hom x z).X n :=
    (L.m (a:=x) (b:=y) (c:=z) hj).flip a
  have hV : finalFace (n:=n) g V a h = -twist l (M (twist t (f W rfl))) :=
    (finalFace_atOutputDegree31 g V a e h hj).trans
      (congrArg (fun z => -twist l (M z)) hread)
  have hw : W.deg+(p-1+0)+r+1=n := by omega
  have hW : finalFace (n:=n) f W a hw = -twist l (M (f W rfl)) :=
    finalFace_atOutputDegree31 f W a rfl hw hj
  rw [hV,hW,twist_map M]
  exact finalFace_signedPrefixPair31 l t (M (f W rfl))

#print axioms finalFace_signedPrefix_cancel31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
