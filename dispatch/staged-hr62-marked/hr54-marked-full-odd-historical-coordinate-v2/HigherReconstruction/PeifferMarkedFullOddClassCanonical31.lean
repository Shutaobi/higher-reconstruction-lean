import HigherReconstruction.PeifferMarkedFullOddCutKernelRead31
import HigherReconstruction.PeifferMarkedFullOddClassRead31

/-! The existing old fullHminus is precisely the class of the actual odd
kernel word lift. The proof runs through the old raw cut representative. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

theorem markedFullOddKernelCycle_class_fullHminus31
    (m : LinearMap.ker (balanced W).bd) :
    markedFullCycleClass31 W (-1) (markedFullOddKernelCycle31 W m) =
      fullHminus W m := by
  obtain ⟨y, rfl⟩ := W.words.fragment.identify.surjective m
  obtain ⟨q, rfl⟩ := W.hMinusInWords.surjective y
  obtain ⟨x, rfl⟩ := (markedFullOddCutClass_surjective31 W.cutModel) q
  let q' : W.cutModel.rawH (-1) := markedFullOddCutClass31 W.cutModel x
  let m' : LinearMap.ker (balanced W).bd := W.words.fragment.identify (W.hMinusInWords q')
  let u : MarkedFullCycle31 W (-1) := Windows.cycles W.cutModel (Windows.signedInternal W) (-1) x
  change markedFullCycleClass31 W (-1) (markedFullOddKernelCycle31 W m') = fullHminus W m'
  have hu :
      markedFullCycleClass31 W (-1) (markedFullOddKernelCycle31 W m') =
        markedFullCycleClass31 W (-1) u := by
    apply (markedFullOddClass_eq_iff_projection31 W _ _).mpr
    exact (markedFullOddKernelCycle_project31 W m').trans (markedFullOddCutKernelRead31 W x)
  have hraw : Windows.raw W.cutModel (Windows.signedInternal W) (-1) q' =
      markedFullCycleClass31 W (-1) u := Windows.raw_mk W.cutModel (Windows.signedInternal W) x
  exact hu.trans (hraw.symm.trans (fullHminus_raw W q').symm)

#print axioms markedFullOddKernelCycle_class_fullHminus31
end HigherReconstruction.PeifferBar.Adjoined
