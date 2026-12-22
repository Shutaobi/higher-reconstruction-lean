import HigherReconstruction.PeifferLiteralNativeTaylorGammaNativeCycle

/-! Read the literal native ternary basis value through the original balanced kernel and selected coefficient. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked

open BarTriangular BarCoderivation BarVariation BarStageRestriction HHPrimitive HHPrimitive.COS HHBarMap
open PeifferLinear PeifferBridge TwoTerm FiniteQuotient FiniteQuotient.Standard
open scoped TensorProduct
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
universe u
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  {A : Order k R M} [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M] {G : A.Model}



local notation "W₁" => Corner.data (C R M) k
local notation "A₁" => Corner.A (C R M) k










section CoefficientTransport
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
  {P : Pack k W.words.fragment.H0} (p : Represents W P)

private theorem coefficient_of_actual_cycle (t : (balanced W).Choice)
    (x y z : W.words.fragment.H0) (q : W.piece 1) (hq : W.d q.val = 0)
    (hread : actualBalancedRead W q.val = gamma (balanced W).act t.σ (fun a b => t.v a b) x y z) :
    ((p.coefficient t).cycle t).val x y z =
      p.e (Periodic.cls (full W) (-1) (BarRead.word W (actualVacuumCycle W q hq))) := by
  let u := actualVacuumCycle W q hq
  let g := gamma (balanced W).act t.σ (fun a b => t.v a b) x y z
  have hu := actualVacuumCycle_exact W q hq
  have hk : (⟨g,((balanced W).representative t t).property.1 x y z⟩ :
      LinearMap.ker (balanced W).bd) = W.words.fragment.projectCycles u :=
    Subtype.ext (hu.2.1.trans hread).symm
  calc
    ((p.coefficient t).cycle t).val x y z =
        (p.coefficient t).e ⟨g,((balanced W).representative t t).property.1 x y z⟩ :=
      (p.coefficient t).cycle_formula t x y z
    _ = p.e (BarRead.negative W (W.words.fragment.projectCycles u)) :=
      congrArg (p.coefficient t).e hk
    _ = p.e (Periodic.cls (full W) (-1) (BarRead.word W u)) := congrArg p.e hu.2.2
/-- The exact native witness, closure, and coefficient comparison, with
the generic W and selected chart kept named during elaboration. -/
def ActualVacuumCoefficientClaim (t : (balanced W).Choice)
    (x y z : W.words.fragment.H0) (r : W.Q) : Prop :=
  ∃ (q : W.piece 1) (hq : W.d q.val = 0),
    q.val = r ∧ ((p.coefficient t).cycle t).val x y z =
      p.e (Periodic.cls (full W) (-1) (BarRead.word W (actualVacuumCycle W q hq)))

private theorem actualVacuumCoefficientClaim_of
    (t : (balanced W).Choice) (x y z : W.words.fragment.H0) (r : W.Q)
    (q : W.piece 1) (hq : W.d q.val = 0) (hval : q.val = r)
    (hread : actualBalancedRead W r = gamma (balanced W).act t.σ (fun a b => t.v a b) x y z) :
    ActualVacuumCoefficientClaim W p t x y z r :=
  ⟨q,hq,hval,coefficient_of_actual_cycle W p t x y z q hq
    ((congrArg (actualBalancedRead W) hval).trans hread)⟩
end CoefficientTransport

/-- The selected raw basis output has its certified original cycle, whose
coefficient is the same normalized cocycle evaluation in the selected chart. -/
theorem actual_native_raw_gamma_coefficient (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let F := (presentation W).taylorQ T.t
    let x := T.M.proj (Finsupp.single a 1)
    let y := T.M.proj (Finsupp.single b 1)
    let z := T.M.proj (Finsupp.single c 1)
    let t := actualPeifferTaylorChoice i
    ActualVacuumCoefficientClaim W i.read t x y z (F (letter (T.M.m [a,b,c]))) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let F := (presentation W).taylorQ T.t
  obtain ⟨q,hv,hq⟩ := actual_native_raw_basis_cycle i a b c ha hb hc
  let x := T.M.proj (Finsupp.single a 1)
  let y := T.M.proj (Finsupp.single b 1)
  let z := T.M.proj (Finsupp.single c 1)
  let t := actualPeifferTaylorChoice i
  exact actualVacuumCoefficientClaim_of W i.read t x y z
    (F (letter (T.M.m [a,b,c]))) q hq hv (actual_native_raw_m₃_gamma i a b c ha hb hc)

#print axioms actual_native_raw_gamma_coefficient
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
