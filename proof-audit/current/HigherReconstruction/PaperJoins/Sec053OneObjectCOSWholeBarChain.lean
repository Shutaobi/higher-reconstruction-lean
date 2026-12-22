import HigherReconstruction.PaperJoins.Sec053OneObjectCOSRawCoreInverse

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OneObjectSigns
open BarTriangular BarCoderivation BarVariation BarMarked HHBarMap

universe u
variable {k J R : Type u} [Field k] [Ring R] [Algebra k R]
variable {Y : AlgebraDG k} (B : HomBasis Y)

/-- Detection on the conilpotent tensor coalgebra, applied to this Y's raw
differential. The two sides are equations of linear maps on the whole bar. -/
theorem wholeBarChain_iff_native (M : Model k J R) (f : List J → Letters k B.I)
    (G : Graded M.g B.g f) (z : f [] = 0) :
    B.raw.b.comp (expand f) = (expand f).comp M.b ↔
      (evalRows B f).comp M.b =
        -(Y.d.comp (evalRows B f)) + DGSide.quadratic M.g (evalRows B f) := by
  have targetRead (w : List J) :
      corestrict (B.raw.b (expand f (word w))) =
        BarVariation.taylor B.raw.m (expand f (word w)) :=
    LinearMap.congr_fun (BarNormalizedDefect.corestrict_insertion B.g B.raw.m) _
  have sourceRead (w : List J) :
      corestrict (expand f (M.b (word w))) = BarVariation.taylor f (M.b (word w)) :=
    LinearMap.congr_fun (BarVariation.corestrict_expand f) _
  have detect : corestrict.comp (defect (expand f) M.b B.raw.b) = 0 ↔
      B.raw.b.comp (expand f) = (expand f).comp M.b :=
    corestrict_defect_iff f M.g B.g G (insertion_odd M.g M.m) (insertion_odd B.g B.raw.m)
  constructor
  · intro h
    apply (chain_iff_core B M f G z).mpr
    intro w
    change B.ev (BarVariation.taylor B.raw.m (expand f (word w))) =
      B.ev (BarVariation.taylor f (M.b (word w)))
    apply congrArg (fun x : Letters k B.I => B.ev x)
    exact (targetRead w).symm.trans ((congrArg (fun x : Words k B.I => corestrict x)
      (LinearMap.congr_fun h (word w))).trans (sourceRead w))
  · intro h
    apply detect.mp
    apply HHBarMap.ext_word
    intro w
    rw [LinearMap.comp_apply, defect, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, map_sub, LinearMap.zero_apply, targetRead w, sourceRead w]
    apply sub_eq_zero.mpr
    exact B.ev.injective (((chain_iff_core B M f G z).mp h) w)

#print axioms wholeBarChain_iff_native
end HigherReconstruction.HHPrimitive.COS.OneObjectSigns
end
