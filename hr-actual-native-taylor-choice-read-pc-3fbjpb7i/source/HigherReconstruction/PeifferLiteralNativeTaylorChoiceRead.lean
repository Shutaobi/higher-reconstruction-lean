import HigherReconstruction.PeifferLiteralNativeTaylorChoice

/-! The actual balanced read of the literal Taylor lift and ternary boundary on the actual selected transfer. -/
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







section Read
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]

/-- Use the original degree −1 vacuum component and the original
balanced differential quotient, not a second choice of representatives. -/
def actualBalancedRead (W : HAdjoin.Data k Λ) : W.Q →ₗ[k] W.words.D :=
  W.words.π.comp W.out1

theorem actualBalancedRead_piece (W : HAdjoin.Data k Λ) (z : W.piece 1) :
    actualBalancedRead W z.val = W.balancedEquiv.symm (W.actual.π z) :=
  (W.balancedEquiv_inv z).symm
end Read

/-- The two inputs and output of the already constructed Choice
are unchanged by the comparison with the actual degree −1 read. -/
theorem actual_choice_Taylor₂_read (i : A.Unmarked G) (a b : A₁) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let E := HHPrimitive.Rebase.sectionZero T.M T.coords
    (actualPeifferTaylorChoice i).v a b =
      actualBalancedRead W (actualCutTaylorLift i (E a) (E b)) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let z : W.piece 1 :=
    ⟨actualCutTaylorLift i (E a) (E b),actualCutTaylorLift_mem i (E a) (E b)⟩
  change W.balancedEquiv.symm (W.actual.π z) = actualBalancedRead W z.val
  exact (actualBalancedRead_piece W z).symm

/-- The concrete ternary boundary is zero under the very same read
as used for the accepted Choice's bilinear coefficient. -/
theorem actual_choice_Taylor₃_read_boundary (i : A.Unmarked G) (a b c : i.transfer.J)
    (ha : i.transfer.M.g a = -1) (hb : i.transfer.M.g b = -1) (hc : i.transfer.M.g c = -1) :
    letI := A.active
    let W := W₁
    let p : Words k i.transfer.J →ₗ[k] W.Q := (presentation W).taylorQ i.transfer.t
    actualBalancedRead W (W.d (p (word [a,b,c]))) = 0 := by
  letI := A.active
  let W := W₁
  let p : Words k i.transfer.J →ₗ[k] W.Q := (presentation W).taylorQ i.transfer.t
  obtain ⟨v,hv,hz⟩ := actual_taylor_F₃_boundary i a b c ha hb hc
  have h : (W.down 1 v).val = W.d (p (word [a,b,c])) := congrArg W.d hv
  exact (congrArg (actualBalancedRead W) h).symm.trans
    ((actualBalancedRead_piece W (W.down 1 v)).trans hz)

#print axioms actualBalancedRead_piece
#print axioms actual_choice_Taylor₂_read
#print axioms actual_choice_Taylor₃_read_boundary
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
