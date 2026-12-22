import HigherReconstruction.ILParameter

/-! The exact canonical stable chart uses the same series action as the
central localisation of the stable algebra. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order

open ResidueDual ResidueDual.Series FiniteQuotient FiniteQuotient.Standard
open PowerSeries IsLocalRing
universe u
set_option maxHeartbeats 900000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 125000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k T M : Type u} [Field k] [CommRing T] [Algebra k T]
  [IsLocalRing T] [IsNoetherianRing T] [IsDomain T]
  [IsAdicComplete (maximalIdeal T) T]
  [AddCommGroup M] [Module T M] [Module k M] [IsScalarTower k T M] [Module.Finite T M]

local notation "S" => Stable T M
local notation "Z" => Subalgebra.center T (Stable T M)

abbrev literalParameter (A : Order k T M) : ParameterChoice k T S :=
  chooseParameter A.res (Standard.stableDim k A.locus.generator)

def literalStableCentre : Algebra Z S :=
  (Subalgebra.center T S).val.toRingHom.toAlgebra'
    (fun z x => (Subalgebra.mem_center_iff.mp z.property x).symm)

theorem literalChosenSeparated (A : Order k T M) :
    letI := parameterAlgebra k S (literalParameter A).ht
    Separated k S := by
  let t := literalParameter A
  letI := parameterAlgebra k S t.ht
  letI := CompletedBarFiniteAdic.finite_complete_maximal (R:=T) S
  exact separated_of_base (k:=k) (T:=T) (M:=S)
    (maximalIdeal T) t.t t.ht (scalar_X (k:=k) (A:=S) t.ht)

theorem literalCentreSeries_apply (A : Order k T M) (b : O k) (x : S) :
    letI := parameterAlgebra k Z (literalParameter A).ht
    letI := literalStableCentre (T:=T) (M:=M)
    letI := parameterAlgebra k S (literalParameter A).ht
    (algebraMap (O k) Z b) • x = b • x := rfl

theorem literalChosenChart_eq_build (A : Order k T M) :
    let t := literalParameter A
    letI := t.closed
    letI := parameterAlgebra k S t.ht
    letI := compatible (k:=k) (A:=S) t.ht
    letI : Module.Finite k (S ⧸ atX k S) := by rw [fibre_eq t.ht]; infer_instance
    (Standard.source k A.locus.generator A.res).chart = build (literalChosenSeparated A) := by
  rfl

#print axioms literalCentreSeries_apply
#print axioms literalChosenChart_eq_build
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
