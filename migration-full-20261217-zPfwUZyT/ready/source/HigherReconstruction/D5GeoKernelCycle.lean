import HigherReconstruction.D5GeoKernelBar
/-! Name the source and target of the actual one-h-word projection
before specialising the ring to End(R⊕M). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace BarRead
open HHPrimitive HHPrimitive.COS HHBarMap HHBarMap.DGSide Periodic PeriodFold
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 125000
set_option maxRecDepth 7600

abbrev Terms := W.words.fragment.Z

def project (x : Terms W) : LinearMap.ker (balanced W).bd :=
  W.words.fragment.projectCycles x

omit [Nontrivial W.words.fragment.H0] in
theorem project_eq (x : Terms W) : project W x = W.words.fragment.projectCycles x := rfl

end BarRead
end HigherReconstruction.D5Contact.Formal.Geometry
