import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroLeftUnitBoundary21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroRightUnitBoundary21

/-! The arity-zero augmentation defect of an original pure tensor is
the sum of its actual horizontal left and right unit-insertion
boundaries. Both keep the same fixed endpoints and original graph
slot. The two face outputs are transported only in the total degree. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem zeroRightUnit_boundaryAt21 (c : T) (q r n : ℤ) (e : q+r=n)
    (x : (M.hom c (F.obj a)).X q) (uB : (M.hom b c).X r) :
    cast (congrArg (NativeKellerMixedBarZero21 F a b) e)
        (nativeKellerMixedBarRightOneBoundary21 F a b (nativeKellerMixedBarZeroUnitIndex21 a b q)
          c r (L.id a) x uB (M.id b)) =
      nativeKellerMixedBarZeroPure21 F a b n
        (⟨a,c,0,q,r,n,e,zero_add n⟩ : NativeKellerMixedBarZeroIndex21 S T n) (L.id a) x uB -
      nativeKellerMixedBarZeroSection21 F a b n
        (times F (A:=Sum.inr b) (B:=Sum.inr c) (C:=Sum.inl a) e x uB) := by
  cases e
  exact nativeKellerMixedBarZeroRightUnit_boundary21 F a b c q r x uB

private theorem zeroAug_reassoc21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (e : (i.leftDegree+i.middleDegree)+i.rightDegree=n)
    (uA : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (uB : (M.hom b i.cutB).X i.rightDegree) :
    times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl a) e
        (times F (A:=Sum.inr i.cutB) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
          (rfl : i.leftDegree+i.middleDegree=i.leftDegree+i.middleDegree) uA x) uB =
      nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarZeroPure21 F a b n i uA x uB) := by
  rw [nativeKellerMixedBarZeroAug_pure21]
  rcases i with ⟨c,d,p,q,r,m,hi,ho⟩
  subst m
  exact Table.Graph.assoc F (A:=Sum.inr b) (B:=Sum.inr d) (C:=Sum.inl c) (D:=Sum.inl a)
    (rfl : p+q=p+q) e uA x uB

theorem nativeKellerMixedBarZeroUnits_boundary_pure21 (n : ℤ) (i : NativeKellerMixedBarZeroIndex21 S T n)
    (uA : (L.hom i.cutA a).X i.leftDegree)
    (x : (M.hom i.cutB (F.obj i.cutA)).X i.middleDegree)
    (uB : (M.hom b i.cutB).X i.rightDegree) :
    let q := i.leftDegree+i.middleDegree
    let e : q+i.rightDegree=n := by have hi := i.inner_eq; have ho := i.outer_eq; dsimp [q]; omega
    let y := times F (A:=Sum.inr i.cutB) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
      (rfl : i.leftDegree+i.middleDegree=q) uA x
    cast (congrArg (NativeKellerMixedBarZero21 F a b) ((add_comm i.innerDegree i.leftDegree).trans i.outer_eq))
        (nativeKellerMixedBarLeftOneBoundary21 F a b (nativeKellerMixedBarZeroLeftUnitSeedIndex21 a i)
          i.cutA i.leftDegree (L.id a) uA x uB) +
      cast (congrArg (NativeKellerMixedBarZero21 F a b) e)
        (nativeKellerMixedBarRightOneBoundary21 F a b (nativeKellerMixedBarZeroUnitIndex21 a b q)
          i.cutB i.rightDegree (L.id a) y uB (M.id b)) =
      nativeKellerMixedBarZeroPure21 F a b n i uA x uB -
        nativeKellerMixedBarZeroSection21 F a b n
          (nativeKellerMixedBarZeroAug21 F a b n (nativeKellerMixedBarZeroPure21 F a b n i uA x uB)) := by
  let q := i.leftDegree+i.middleDegree
  let e : q+i.rightDegree=n := by have hi := i.inner_eq; have ho := i.outer_eq; dsimp [q]; omega
  let y := times F (A:=Sum.inr i.cutB) (B:=Sum.inl i.cutA) (C:=Sum.inl a)
    (rfl : i.leftDegree+i.middleDegree=q) uA x
  let V := NativeKellerMixedBarZero21 F a b
  let z := nativeKellerMixedBarZeroPure21 F a b n i uA x uB
  let w := nativeKellerMixedBarZeroLeftUnitNormalized21 F a b n i uA x uB
  let v := times F (A:=Sum.inr b) (B:=Sum.inr i.cutB) (C:=Sum.inl a) e y uB
  let left : V n := cast (congrArg V ((add_comm i.innerDegree i.leftDegree).trans i.outer_eq))
    (nativeKellerMixedBarLeftOneBoundary21 F a b (nativeKellerMixedBarZeroLeftUnitSeedIndex21 a i)
      i.cutA i.leftDegree (L.id a) uA x uB)
  let right : V n := cast (congrArg V e)
    (nativeKellerMixedBarRightOneBoundary21 F a b (nativeKellerMixedBarZeroUnitIndex21 a b q)
      i.cutB i.rightDegree (L.id a) y uB (M.id b))
  have hL : left=z-w := nativeKellerMixedBarZeroLeftUnit_boundary21 F a b n i uA x uB
  have hR : right=w-nativeKellerMixedBarZeroSection21 F a b n v :=
    zeroRightUnit_boundaryAt21 F a b i.cutB q i.rightDegree n e y uB
  have hv : v=nativeKellerMixedBarZeroAug21 F a b n z := zeroAug_reassoc21 F a b n i e uA x uB
  change left+right=z-nativeKellerMixedBarZeroSection21 F a b n (nativeKellerMixedBarZeroAug21 F a b n z)
  calc
    _ = (z-w)+(w-nativeKellerMixedBarZeroSection21 F a b n v) :=
      congrArg₂ (fun s t : V n => s+t) hL hR
    _ = z-nativeKellerMixedBarZeroSection21 F a b n v := sub_add_sub_cancel z w _
    _ = _ := congrArg (fun t => z-nativeKellerMixedBarZeroSection21 F a b n t) hv

#print axioms nativeKellerMixedBarZeroUnits_boundary_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
