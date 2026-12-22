import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoEntryCore
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem twoD_low (q : ℤ) (x : LowWord k K (A:=A) (B:=B) q) :
    twoIn k K (q+1) (twoD k K q (x,0)) = lowIn k K (q+1) (lowD k K q x) := by
  let L := lowD k K (A:=A) (B:=B) q
  let M := mergeLow k K (A:=A) (B:=B) q
  let I := internalTwo k K (A:=A) (B:=B) q
  let J := wordIn k K (A:=A) (B:=B) 2 (q+1)
  let e := twoIn k K (A:=A) (B:=B) (q+1)
  let out := lowIn k K (q+1) (L x)
  have hx : L x + M 0 = L x :=
    (congrArg (fun y => L x + y) (map_zero M)).trans (add_zero _)
  have hD : twoD k K q (x,0) = (L x,0) := Prod.ext hx (map_zero I)
  calc
    _ = e (L x,0) := congrArg e hD
    _ = out + J 0 := rfl
    _ = out + 0 := congrArg (fun y => out + y) (map_zero J)
    _ = _ := add_zero _
#print axioms twoD_low
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
