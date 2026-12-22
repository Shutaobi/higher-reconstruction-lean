import HigherReconstruction.DiagonalKellerNativeGraphMixedBarRightOneFaces21

/-! After the left exterior slot is a unit, insert the original
right exterior identity. The actual (0,1) horizontal boundary
moves the exterior B-arrow onto the same graph slot. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarZeroRightUnitInputIndex21 (c : T) (q r : ℤ) :
    NativeKellerMixedBarZeroIndex21 S T (q+r) :=
  ⟨a,c,0,q,r,q+r,rfl,zero_add _⟩

private theorem rightUnit_times_heq21 {c : T} (r s : ℤ) (e : r+0=s)
    (uB : (M.hom b c).X r) :
    HEq (times F (A:=Sum.inr b) (B:=Sum.inr b) (C:=Sum.inr c) e uB (M.id b)) uB := by
  have h : s=r := e.symm.trans (add_zero r)
  cases h
  exact heq_of_eq ((Table.Graph.unit F (s:=Sum.inr b) (t:=Sum.inr c) uB).2)

theorem nativeKellerMixedBarZeroRightUnit_boundary21 (c : T) (q r : ℤ)
    (x : (M.hom c (F.obj a)).X q) (uB : (M.hom b c).X r) :
    nativeKellerMixedBarRightOneBoundary21 F a b (nativeKellerMixedBarZeroUnitIndex21 a b q)
        c r (L.id a) x uB (M.id b) =
      nativeKellerMixedBarZeroPure21 F a b (q+r) (nativeKellerMixedBarZeroRightUnitInputIndex21 a c q r)
        (L.id a) x uB -
      nativeKellerMixedBarZeroSection21 F a b (q+r)
        (times F (A:=Sum.inr b) (B:=Sum.inr c) (C:=Sum.inl a) (rfl : q+r=q+r) x uB) := by
  let i := nativeKellerMixedBarZeroUnitIndex21 a b q
  let y := times F (A:=Sum.inr b) (B:=Sum.inr c) (C:=Sum.inl a) (rfl : q+r=q+r) x uB
  let v := times F (A:=Sum.inr b) (B:=Sum.inr b) (C:=Sum.inr c)
    (rfl : r+0=r+0) uB (M.id b)
  have hOuterRead (r' : ℤ) (h : r'=r) (e : q+r'=q+r) (wB : (M.hom b c).X r')
      (hw : HEq wB uB) :
      nativeKellerMixedBarZeroPure21 F a b (q+r) (⟨a,c,0,q,r',q+r,e,zero_add _⟩ :
        NativeKellerMixedBarZeroIndex21 S T (q+r)) (L.id a) x wB =
      nativeKellerMixedBarZeroPure21 F a b (q+r) (nativeKellerMixedBarZeroRightUnitInputIndex21 a c q r)
        (L.id a) x uB := by
    cases h
    have hw' := eq_of_heq hw
    cases hw'
    rfl
  have hOuter : nativeKellerMixedBarRightOneOuterFace21 F a b i c r (L.id a) x uB (M.id b) =
      nativeKellerMixedBarZeroPure21 F a b (q+r) (nativeKellerMixedBarZeroRightUnitInputIndex21 a c q r)
        (L.id a) x uB :=
    hOuterRead (r+0) (add_zero r) (i.rightOneOuter c r).inner_eq v
      (rightUnit_times_heq21 F b r (r+0) rfl uB)
  have hSeam : nativeKellerMixedBarRightOneSeamFace21 F a b i c r (L.id a) x uB (M.id b) =
      nativeKellerMixedBarZeroSection21 F a b (q+r) y :=
    (nativeKellerMixedBarZeroSection_pure21 F a b (q+r) y).symm
  change nativeKellerMixedBarRightOneOuterFace21 F a b i c r (L.id a) x uB (M.id b) -
      nativeKellerMixedBarRightOneSeamFace21 F a b i c r (L.id a) x uB (M.id b) = _
  exact congrArg₂ (fun z z' : NativeKellerMixedBarZero21 F a b (q+r) => z-z') hOuter hSeam

#print axioms nativeKellerMixedBarZeroRightUnit_boundary21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
