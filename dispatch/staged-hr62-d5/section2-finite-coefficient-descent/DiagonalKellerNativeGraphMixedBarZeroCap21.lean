import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamCompare21

/-! Degree-q restriction of the original coefficient product to the
literal arity-(0,0) nil tensors. No additional shift or phase enters
this restriction: its A-prefix degree is zero. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarZeroHomIndex21 (m : ℤ) : NativeGraphKellerIndex21 b a :=
  ⟨a,b,.nil a,m,.nil b⟩

theorem nativeKellerMixedBarZeroHomIndex_degree21 (m q : ℤ) :
    nativeGraphKellerCellOutDegree21 (nativeKellerMixedBarZeroHomIndex21 a b m) q=m+q := by
  change (0+(m+0))+q=m+q
  omega

def nativeKellerMixedBarZeroCap21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (m : ℤ) : (M.hom b (F.obj a)).X m →ₗ[k] (M.hom b (F.obj a)).X (m+q) :=
  nativeKellerMixedSeamTargetCap21 F (nativeKellerMixedBarZeroHomIndex21 a b m) q
    (nativeKellerMixedBarZeroHomIndex_degree21 a b m q)
    (nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit)
    (nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit) C

theorem nativeKellerMixedBarZeroCap_read21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (m : ℤ) (z : (M.hom b (F.obj a)).X m) :
    nativeKellerMixedBarZeroCap21 F a b q C m z =
      Eq.ndrec (motive:=(M.hom b (F.obj a)).X)
        (C b a (nativeKellerMixedBarZeroHomIndex21 a b m)
          (nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit ⊗ₜ[k]
            (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit)))
        (nativeKellerMixedBarZeroHomIndex_degree21 a b m q) :=
  nativeKellerMixedSeamTargetCap_read21 F (nativeKellerMixedBarZeroHomIndex21 a b m) q
    (nativeKellerMixedBarZeroHomIndex_degree21 a b m q)
    (nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit)
    (nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit) C z

#print axioms nativeKellerMixedBarZeroHomIndex_degree21
#print axioms nativeKellerMixedBarZeroCap21
#print axioms nativeKellerMixedBarZeroCap_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
