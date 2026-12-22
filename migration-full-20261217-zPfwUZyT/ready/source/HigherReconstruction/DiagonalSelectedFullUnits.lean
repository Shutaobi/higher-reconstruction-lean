import HigherReconstruction.DiagonalSelectedFullKoszul
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open DiagonalOrdinary Characteristic.K Characteristic.K.Axis.Residual
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
  {A : Type z}

def UnitRows (u : A) (F : Rows k I A) : Prop :=
  F [u] = (1,0) ∧ ∀ w, u ∈ w → 2 ≤ w.length → F w = 0

theorem unitRows_iff (ι : k →+* K) (u : A) (F : Rows k I A) :
    UnitRows u (changeRows ι F) ↔ UnitRows u F := by
  constructor
  · rintro ⟨unit,non⟩
    refine ⟨flat_inj ι (unit.trans (flat_unit ι).symm),fun w hw hl => flat_inj ι ?_⟩
    rw [map_zero]
    exact non w hw hl
  · rintro ⟨unit,non⟩
    refine ⟨by rw [changeRows,unit,flat_unit],fun w hw hl => ?_⟩
    rw [changeRows,non w hw hl,map_zero]

namespace SideData
variable {F : ℤ → Type}

theorem strict_change (S : SideData k I false F) (u : Sigma F) (ι : k →+* K) :
    UnitRows u (S.change ι).out ↔ UnitRows u S.out :=
  unitRows_iff ι u S.out

#print axioms strict_change
end SideData
#print axioms unitRows_iff
end HigherReconstruction.ContactDescent.Small
end
