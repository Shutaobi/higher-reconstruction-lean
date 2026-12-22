import D5ActualPublishedClosedFibreSameUSectionProjectorMatrix

/-! Two genuine finite free retracts of one and the same module need
not choose the same rank. Between their different coordinate spaces
the literal inclusion-after-projection has the following columns,
and the two mixed products are exactly their given projectors. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u

namespace NativeActualFibreWindowFreeSectionSplit
variable {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M]
variable (S T : NativeActualFibreWindowFreeSectionSplit B M)

def rectTo : Fin T.n → Fin S.n → B :=
  fun j k => T.inclusion (S.projection (Pi.single k 1)) j

theorem rectTo_apply (x : Fin S.n → B) (j : Fin T.n) :
    (∑ k : Fin S.n, S.rectTo T j k * x k) = T.inclusion (S.projection x) j := by
  let f : (Fin S.n → B) →ₗ[B] (Fin T.n → B) := T.inclusion.comp S.projection
  let v := Pi.basisFun B (Fin S.n)
  have hv (k : Fin S.n) : v k = Pi.single k 1 := Pi.basisFun_apply B (Fin S.n) k
  have hx : (∑ k : Fin S.n, x k • v k) = x := by
    simpa only [v, Pi.basisFun_repr] using v.sum_repr x
  calc
    _ = ∑ k : Fin S.n, (x k • f (v k)) j := by
      apply Finset.sum_congr rfl
      intro k _
      change f (Pi.single k 1) j * x k = x k * f (v k) j
      rw [hv k]
      exact mul_comm _ _
    _ = f (∑ k : Fin S.n, x k • v k) j := by
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul]
    _ = _ := congrArg (fun y : Fin S.n → B => f y j) hx

theorem rectTo_roundtrip (j k : Fin S.n) :
    (∑ a : Fin T.n, T.rectTo S j a * S.rectTo T a k) = S.scalarMatrix j k := by
  let x : Fin S.n → B := Pi.single k 1
  let y : Fin T.n → B := T.inclusion (S.projection x)
  calc
    _ = S.inclusion (T.projection y) j := T.rectTo_apply S y j
    _ = S.projector x j :=
      congrArg (fun z : M => S.inclusion z j) (DFunLike.congr_fun T.split (S.projection x))
    _ = _ := (S.scalarMatrix_col j k).symm

end NativeActualFibreWindowFreeSectionSplit

#print axioms NativeActualFibreWindowFreeSectionSplit.rectTo
#print axioms NativeActualFibreWindowFreeSectionSplit.rectTo_apply
#print axioms NativeActualFibreWindowFreeSectionSplit.rectTo_roundtrip
end HigherReconstruction.D5ActualAffine
end
