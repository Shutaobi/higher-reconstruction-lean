import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotal21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroCap21

/-! The literal unit section on the original graded exterior total.
It lands in the previously named arity-(0,0) nil index, with both
original closed exterior identities and the two native nil scalars. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

def nativeKellerMixedBarExteriorTotalUnitIndex21 (a : S) (b : T) (n : ℤ) :
    NativeKellerMixedBarExteriorIndex21 S T n :=
  ⟨b,a,nativeKellerMixedBarZeroHomIndex21 a b n,0,0,by
    change 0+((0+(n+0))+0+0)=n
    omega⟩

def nativeKellerMixedBarExteriorTotalSectionCell21 (n : ℤ) :
    (M.hom b (F.obj a)).X n →ₗ[k]
      NativeKellerMixedBarGradedExteriorCell21 F a b n (nativeKellerMixedBarExteriorTotalUnitIndex21 a b n) :=
  let O := (L.hom a a).X 0
  let A := nativeHochTensor31 L (.nil a)
  let P := (M.hom b (F.obj a)).X n
  let B := nativeHochTensor31 M (.nil b)
  let R := (M.hom b b).X 0
  let α := nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit
  let β := nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit
  let insB := (TensorProduct.mk k P B).flip β
  let insA := TensorProduct.mk k A (P ⊗[k] B) α
  let insR := (TensorProduct.mk k (A ⊗[k] (P ⊗[k] B)) R).flip (M.id b)
  let insL := TensorProduct.mk k O ((A ⊗[k] (P ⊗[k] B)) ⊗[k] R) (L.id a)
  insL.comp (insR.comp (insA.comp insB))

theorem nativeKellerMixedBarExteriorTotalSectionCell_pure21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarExteriorTotalSectionCell21 F a b n x =
      L.id a ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) (.nil a) PUnit.unit) ⊗ₜ[k]
        (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil b) PUnit.unit)) ⊗ₜ[k] M.id b) :=
  rfl

def nativeKellerMixedBarExteriorTotalSection21 (n : ℤ) :
    (M.hom b (F.obj a)).X n →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b n :=
  (nativeKellerMixedBarExteriorTotalPut21 F a b n (nativeKellerMixedBarExteriorTotalUnitIndex21 a b n)).comp
    (nativeKellerMixedBarExteriorTotalSectionCell21 F a b n)

theorem nativeKellerMixedBarExteriorTotalSection_put21 (n : ℤ) (x : (M.hom b (F.obj a)).X n) :
    nativeKellerMixedBarExteriorTotalSection21 F a b n x =
      nativeKellerMixedBarExteriorTotalPut21 F a b n (nativeKellerMixedBarExteriorTotalUnitIndex21 a b n)
        (nativeKellerMixedBarExteriorTotalSectionCell21 F a b n x) :=
  rfl

#print axioms nativeKellerMixedBarExteriorTotalUnitIndex21
#print axioms nativeKellerMixedBarExteriorTotalSection21
#print axioms nativeKellerMixedBarExteriorTotalSectionCell_pure21
#print axioms nativeKellerMixedBarExteriorTotalSection_put21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
