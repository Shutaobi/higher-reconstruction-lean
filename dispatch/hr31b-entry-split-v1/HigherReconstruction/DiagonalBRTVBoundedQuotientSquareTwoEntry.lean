import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoEntryLow
import HigherReconstruction.DiagonalBRTVBoundedQuotientSquareTwoZeroAll
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {A B : BoundedCoh R}

theorem twoD_length_two (q : ℤ) (z : (block k K A 2 B q : Type (u+1))) :
    twoIn k K (q+1) (twoD k K q (0,z)) = dTwo k K q z := by
  let L := lowD k K (A:=A) (B:=B) q
  let M := mergeLow k K (A:=A) (B:=B) q
  let I := internalTwo k K (A:=A) (B:=B) q
  let T := mergeTwo k K (A:=A) (B:=B) q
  let J0 := wordIn k K (A:=A) (B:=B) 0 (q+1)
  let J1 := wordIn k K (A:=A) (B:=B) 1 (q+1)
  let J2 := wordIn k K (A:=A) (B:=B) 2 (q+1)
  let e := twoIn k K (A:=A) (B:=B) (q+1)
  have hz : L 0 + M z = M z :=
    (congrArg (fun y => y + M z) (map_zero L)).trans (zero_add _)
  have hD : twoD k K q (0,z) = (M z, I z) := Prod.ext hz rfl
  calc
    _ = e (M z, I z) := congrArg e hD
    _ = (J0 0 + J1 (T z)) + J2 (I z) := rfl
    _ = (0 + J1 (T z)) + J2 (I z) :=
      congrArg (fun y : Word k K A B (q+1) => (y + J1 (T z)) + J2 (I z)) (map_zero J0)
    _ = J1 (T z) + J2 (I z) :=
      congrArg (fun y : Word k K A B (q+1) => y + J2 (I z)) (zero_add _)
    _ = _ := rfl
#print axioms twoD_length_two
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
