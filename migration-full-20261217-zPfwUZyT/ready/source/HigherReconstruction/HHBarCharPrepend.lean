import HigherReconstruction.HHBarCharFreeAxis

/-! No Wick correction on words supported on omitted and period axes.
The hypotheses here refer to literal operators on the completed exterior module. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedMixedReduction CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}

section Universal
variable {A : Type*} [CommRing A] {J' : Type*} [Fintype J']
theorem symbol_prepend (u : A) (H : Module.Dual A (J' → A) →ₗ[A] (J' → A))
    (v : Pair A (J' → A)) (t : Ops A (J' → A)) :
    endSymbol u H (generator u H v * t) =
      ExteriorAlgebra.ι A v * endSymbol u H t +
       contract (mixedBilin u H v) (endSymbol u H t) := by
  obtain ⟨x,rfl⟩ := (representEquiv u H).surjective t
  rw [representEquiv_apply,← represent_ι,← map_mul,endSymbol_rep,
    KoszulWick.symbol_wedge,endSymbol_rep]
end Universal

def kernelPair (F : P k I) (i : Option I) : Module.Dual (S k I) (MixedVectors k I) :=
  mixedBilin period (corr (embedPotential F)) (0,LinearMap.proj i)

theorem shift_zero (hm : Flow.Maximal T F) {j : Option I} (hj : freeAxis T j) :
    shifted period (corr (embedPotential F)) (0,LinearMap.proj j) = 0 := by
  rw [shifted_apply]; dsimp only; rw [corr_basis,hEntry_zero hm j hj,smul_zero,sub_zero]

theorem pair_zero (hm : Flow.Maximal T F) (i : Option I) {j : Option I} (hj : freeAxis T j) :
    kernelPair F i (0, LinearMap.proj j) = 0 := by
  change (shifted period (corr (embedPotential F)) (0,LinearMap.proj j)) i = 0
  rw [shift_zero hm hj]
  rfl

def Normal (F : P k I) (z : Form k I) : Prop :=
  ∀ i, contract (kernelPair F i) (cLiftExterior z) = 0

omit [CharZero k] in
theorem lift_put (i : Option I) (z : Form k I) :
    cLiftExterior (Residual.put (Target k I) i z) =
      ExteriorAlgebra.ι (S k I) (0,LinearMap.proj i) * cLiftExterior z := by
  rw [Residual.put,wedge_apply,map_mul,cLiftExterior,
    SemilinearExterior.map_ι,cVectorLift_basis]

theorem normal_step (hm : Flow.Maximal T F) {j : Option I} (hj : freeAxis T j)
    {z : Form k I} (hz : Normal F z) :
    Normal F (Residual.put (Target k I) j z) := by
  intro i
  rw [lift_put,CliffordAlgebra.contractLeft_ι_mul,pair_zero hm i hj,
      zero_smul,hz i,mul_zero,sub_zero]

theorem lift_prepend (hm : Flow.Maximal T F) {j : Option I} (hj : freeAxis T j)
    {z : Form k I} (hz : Normal F z) :
    liftEnd F (Residual.put (Target k I) j z) =
       Residual.take (S k I) j * liftEnd F z := by
  let v : MixedVectors k I := (0,LinearMap.proj j)
  have e : generator period (corr (embedPotential F)) v = Residual.take (S k I) j := by
    unfold v; rw [generator_apply,shift_zero hm hj,map_zero,zero_add]
  apply (diagonalSymbol F).injective
  rw [← e]
  have ident (x : Form k I) : endSymbol period (corr (embedPotential F)) (liftEnd F x) =
      cLiftExterior x := (diagonalSymbol F).apply_symm_apply _
  change endSymbol period (corr (embedPotential F)) _ =
      endSymbol period (corr (embedPotential F)) _
  rw [ident,lift_put,symbol_prepend,ident]
  rw [show contract (mixedBilin period (corr (embedPotential F)) v) (cLiftExterior z) = 0 from hz j,add_zero]

#print axioms symbol_prepend
#print axioms normal_step
#print axioms lift_prepend
end HigherReconstruction.Characteristic.K
