import HigherReconstruction.DiagonalBRTVQuasiFromHZeroShifts31
import HigherReconstruction.DiagonalBRTVBoundedQuotientTargetEvalH31

/-! The actual arbitrary-word evaluator induces all-degree isomorphisms
as soon as its own H⁰ maps are bijective and the native source shifts
are given. There is no extra target-universe or shift axiom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open BoundedCoh
open PointRecovery.Morita (Table)
universe u v w
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (K : BoundedCoh R → Prop) {O : Type w}
variable {T : Table.{u,v,w} k O} {obj : BoundedCoh R → O}
variable (G : WordTargetGen31 k K T obj)
variable (hZero : WordTargetZeroComm31 k K G) (hId : WordTargetIdLaw31 k K G)
variable (hMul : WordTargetZeroMul31 k K G) (hE : WordTargetEpsDiff31 k K G)

theorem wordTargetH_bijective_from_HZero31
    (hShifts : (nativeWordTable31 k K).Shifts)
    (hH0 : ∀ A B : BoundedCoh R,
      Function.Bijective (wordTargetH31 k K G hZero hId hMul hE A B 0))
    (A B : BoundedCoh R) (n : ℤ) :
    Function.Bijective (wordTargetH31 k K G hZero hId hMul hE A B n) :=
  Table.degreewise_bijective_of_HZero_shifts31
    (L:=nativeWordTable31 k K) (M:=T) obj
    (fun A B n z => wordTargetH31 k K G hZero hId hMul hE A B n z)
    (wordTargetH_id31 k K G hZero hId hMul hE)
    (fun e y x => wordTargetH_comp31 k K G hZero hId hMul hE e y x)
    hShifts hH0 A B n

#print axioms wordTargetH_bijective_from_HZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
