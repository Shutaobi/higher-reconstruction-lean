import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroD21

/-! The unit section of the free arity-(0,0) mixed graph family
commutes with the actual internal tensor differential. Its two
unary exterior contributions vanish by the original closed units. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights
open scoped Classical DirectSum TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

theorem nativeKellerMixedBarZeroSection_chain21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarZeroD21 F a b n (nativeKellerMixedBarZeroSection21 F a b n x) =
      nativeKellerMixedBarZeroSection21 F a b (n+1) ((M.hom b (F.obj a)).d n x) := by
  let i := nativeKellerMixedBarZeroUnitIndex21 a b n
  let j := nativeKellerMixedBarZeroUnitIndex21 a b (n+1)
  let dx := (M.hom b (F.obj a)).d n x
  have hL : nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft
      ((L.hom a a).d 0 (L.id a)) x (M.id b)=0 := by
    simp only [L.closed,nativeKellerMixedBarZeroPure21,TensorProduct.zero_tmul,map_zero]
  have hR : nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight (L.id a) x
      ((M.hom b b).d 0 (M.id b))=0 := by
    simp only [M.closed,nativeKellerMixedBarZeroPure21,TensorProduct.tmul_zero,map_zero]
  have hM : nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle (L.id a) dx (M.id b) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) j (L.id a) dx (M.id b) := rfl
  have h : nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseLeft
        ((L.hom a a).d 0 (L.id a)) x (M.id b) +
      twist 0 (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseMiddle (L.id a) dx (M.id b)) +
      twist (0+n) (nativeKellerMixedBarZeroPure21 F a b (n+1) i.raiseRight (L.id a) x
        ((M.hom b b).d 0 (M.id b))) =
      nativeKellerMixedBarZeroPure21 F a b (n+1) j (L.id a) dx (M.id b) := by
    rw [hL,hM,hR]
    simp [twist]
  simp only [nativeKellerMixedBarZeroSection_pure21,nativeKellerMixedBarZeroD_pure21]
  exact h

#print axioms nativeKellerMixedBarZeroSection_chain21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
