import HigherReconstruction.HR67OriginalPCNoHCohRepresentative
import HigherReconstruction.GJFunctor

/-! The exact Change.after used by the original bridge transports
a no-h H⁰ representative by the underlying marked PC Change. -/
noncomputable section
namespace HigherReconstruction.PCDual.Ordinary
open CompletedFiltration PCTensor GZ.Jacobi
universe u
variable {k : Type u} [Field k]

namespace PC.Change
variable {S T : PC k} (f : Change S T)

theorem after_originalPCNoH_class (x : (whole S.space.data.pc).Z 0) :
    Coh.arrow f.after (Coh.classOf S.adjoin (originalPCNoHCycle S x)) =
      Coh.classOf T.adjoin
        (originalPCNoHCycle T ((wholeMap f.hom.f).cycles 0 x)) := by
  let z := originalPCNoHCycle S x
  let y := (wholeMap f.hom.f).cycles 0 x
  let g : Compatible f.after.toMap.chain (whole S.adjoin.gr) (whole T.adjoin.gr) :=
    wholeMap f.after.toMap.chain
  let a : S.original.T := (originalPCZeroCoeffCycle S x).val
  have hval : f.before.alg a = (originalPCZeroCoeffCycle T y).val := Subtype.ext rfl
  have hcyc : g.cycles 0 z = originalPCNoHCycle T y := by
    apply Subtype.ext
    change f.after.alg ((embed S.unit).alg a) =
      (embed T.unit).alg (originalPCZeroCoeffCycle T y).val
    exact (Ordinary.Change.on_base f.hom S.unit T.unit f.one f.quasi a).trans
      (congrArg ((embed T.unit).alg) hval)
  change g.onH 0 (Submodule.Quotient.mk z) = Coh.classOf T.adjoin (originalPCNoHCycle T y)
  exact (g.onH_mk 0 z).trans (congrArg (Coh.classOf T.adjoin) hcyc)

#print axioms after_originalPCNoH_class
end PC.Change
end HigherReconstruction.PCDual.Ordinary
end
