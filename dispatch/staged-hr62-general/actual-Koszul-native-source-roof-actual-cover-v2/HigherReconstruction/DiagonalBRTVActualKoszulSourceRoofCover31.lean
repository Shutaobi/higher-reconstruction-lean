import HigherReconstruction.DiagonalBRTVActualBoundedKoszulDiskAcyclic31
import HigherReconstruction.DiagonalBRTVActualKoszulSourceRoof31

/-! Every object of the original bounded strict K category has its
checked actual free disk as an acyclic termwise onto cover. This fills
the source-roof covering condition without supplying a roof equality
criterion or changing the quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}

theorem nativeKoszulAcyclicCovers_actual31 : NativeKoszulAcyclicCovers31 F := by
  intro B
  exact ⟨actualBoundedKoszulDisk31 B,actualBoundedKoszulDiskProj31 B,
    actualBoundedKoszulDisk_acyclic31 B, actualBoundedKoszulDiskProj_onto31 B⟩

variable [IsNoetherianRing (P k I)]

theorem nativeKoszul_every_arrow_has_actual_source_roof31
    {A B : KoszulBounded31 F} (f : (q31 F).obj A ⟶ (q31 F).obj B) :
    NativeKoszulSourceRoofAt31 f :=
  nativeKoszul_every_arrow_has_source_roof31 nativeKoszulAcyclicCovers_actual31 f

#print axioms nativeKoszulAcyclicCovers_actual31
#print axioms nativeKoszul_every_arrow_has_actual_source_roof31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
