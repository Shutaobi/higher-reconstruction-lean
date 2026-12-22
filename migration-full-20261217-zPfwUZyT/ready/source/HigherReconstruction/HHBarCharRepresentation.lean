import HigherReconstruction.HHBarCharPrepend

/-! For the value on the lifted unit, replace any Koszul cocycle by
a constant-supported expression whose actual completed operator lies
in the span of pure contractions in free slots. This replacement need
not itself be closed: the conclusion compares only evaluations. -/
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
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}

abbrev SourceEnd (k I : Type*) [Field k] := Ops (S k I) (SourceVectors k I)

omit [CharZero k] in
theorem normal_one (F : P k I) : Normal F 1 := by
  intro i
  rw [map_one]
  exact CliffordAlgebra.contractLeft_one 0 _

omit [CharZero k] in
theorem normal_add {x y : Form k I} (hx : Normal F x) (hy : Normal F y) : Normal F (x+y) := by
  intro i
  rw [map_add,map_add,hx i,hy i,add_zero]

omit [CharZero k] in
theorem normal_smul {x : Form k I} (hx : Normal F x) (r : Target k I) : Normal F (r • x) := by
  intro i
  have h : cLiftExterior (r • x) = sectionMap r • cLiftExterior x :=
    SemilinearExterior.map_scalar sectionMap cVectorLift r x
  rw [h,map_smul,hx i,smul_zero]

omit [CharZero k] in
theorem lift_smul (F : P k I) (r : Target k I) (x : Form k I) :
    liftEnd F (r • x) = sectionMap r • liftEnd F x := by
  have h : cLiftExterior (r • x) = sectionMap r • cLiftExterior x :=
    SemilinearExterior.map_scalar sectionMap cVectorLift r x
  rw [liftEnd,liftEnd,h,map_smul]

theorem represented (hm : Flow.Maximal T F) (x : cycles (DiagonalForms.complex F) n)
    (Q : SourceEnd k I → Prop)
    (one : Q 1) (add : ∀ X Y, Q X → Q Y → Q (X+Y))
    (smul : ∀ r : S k I, ∀ X, Q X → Q (r • X))
    (step : ∀ i, freeAxis T i → ∀ X, Q X → Q (Residual.take (S k I) i * X)) :
    ∃ z : Form k I, constant k I z = constant k I x.val.val ∧ Q (liftEnd F z) := by
  let W (v : Residual.Forms (Periodic k) (Option I)) :=
    ∃ z : Form k I, constant k I z = v ∧ Normal F z ∧ Q (liftEnd F z)
  suffices h : W (constant k I x.val.val) from
    h.imp fun _ e => ⟨e.1,e.2.2⟩
  refine support hm x W ?_ ?_ ?_ ?_
  · exact ⟨1,map_one _,normal_one _,by rwa [DiagonalForms.lift_one_word]⟩
  · rintro _ _ ⟨a,rfl,ha,qa⟩ ⟨b,rfl,hb,qb⟩
    refine ⟨a+b,map_add _ _ _,normal_add ha hb,?_⟩
    rw [liftEnd,map_add,map_add]
    exact add _ _ qa qb
  · rintro r _ ⟨a,rfl,ha,qa⟩
    let t := residueSection k I r
    refine ⟨t • a,?_,normal_smul ha t,?_⟩
    · rw [constant,Residual.reduce_smul,show origin k I t = r from section_id I _]
    · rw [lift_smul]
      exact smul _ _ qa
  · rintro i hi _ ⟨a,rfl,ha,qa⟩
    refine ⟨Residual.put (Target k I) i a,Residual.reduce_put _ _ _,
      normal_step hm hi ha,?_⟩
    rw [lift_prepend hm hi ha]
    exact step i hi _ qa

#print axioms represented
end HigherReconstruction.Characteristic.K
