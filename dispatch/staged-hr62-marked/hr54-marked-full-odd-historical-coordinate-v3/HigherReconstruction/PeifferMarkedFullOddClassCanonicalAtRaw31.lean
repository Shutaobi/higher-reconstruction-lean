import HigherReconstruction.PeifferMarkedFullOddCutKernelRead31
import HigherReconstruction.PeifferMarkedFullOddClassRead31

/-! Freeze the same raw cut map, then check the square on an actual cut
cycle before passing to all classes. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
universe u

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ)

def markedFullOddCutKernel31 (x : W.cutModel.rawZ (-1)) :
    LinearMap.ker (balanced W).bd :=
  W.words.fragment.identify (W.hMinusInWords (markedFullOddCutClass31 W.cutModel x))

theorem markedFullOddCutKernel_surjective31 :
    Function.Surjective (markedFullOddCutKernel31 W) :=
  W.words.fragment.identify.surjective.comp
    (W.hMinusInWords.surjective.comp (markedFullOddCutClass_surjective31 W.cutModel))

theorem markedFullOddKernelCycle_class_fullHminus_atRaw31 (x : W.cutModel.rawZ (-1)) :
    markedFullCycleClass31 W (-1) (markedFullOddKernelCycle31 W (markedFullOddCutKernel31 W x)) =
      fullHminus W (markedFullOddCutKernel31 W x) := by
  let q : W.cutModel.rawH (-1) := markedFullOddCutClass31 W.cutModel x
  let m : LinearMap.ker (balanced W).bd := markedFullOddCutKernel31 W x
  let u : MarkedFullCycle31 W (-1) := Windows.cycles W.cutModel (Windows.signedInternal W) (-1) x
  have hProj : W.words.fragment.π (W.out1 (markedFullOddKernelCycle31 W m).val) =
      W.words.fragment.π (W.out1 u.val) :=
    (markedFullOddKernelCycle_project31 W m).trans (markedFullOddCutKernelRead31 W x)
  have hClass : markedFullCycleClass31 W (-1) (markedFullOddKernelCycle31 W m) =
      markedFullCycleClass31 W (-1) u :=
    (markedFullOddClass_eq_iff_projection31 W _ _).mpr hProj
  have hRaw : Windows.raw W.cutModel (Windows.signedInternal W) (-1) q =
      markedFullCycleClass31 W (-1) u :=
    Windows.raw_mk W.cutModel (Windows.signedInternal W) (i := (-1 : ℤ)) x
  have hOld : fullHminus W m = Windows.raw W.cutModel (Windows.signedInternal W) (-1) q :=
    fullHminus_raw W q
  exact hClass.trans (hRaw.symm.trans hOld.symm)

#print axioms markedFullOddCutKernel_surjective31
#print axioms markedFullOddKernelCycle_class_fullHminus_atRaw31
end HigherReconstruction.PeifferBar.Adjoined
