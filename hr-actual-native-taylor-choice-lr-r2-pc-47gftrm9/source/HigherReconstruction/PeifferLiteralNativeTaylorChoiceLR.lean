import HigherReconstruction.PeifferLiteralNativeTaylorChoiceRead

/-! The exact graded left/right actions under the same Taylor balanced read on the actual selected transfer. -/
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








section Graded
variable {Λ : Type u} [Ring Λ] [Algebra k Λ]

/-- A word in the original grade −1 piece, with the actual constant
left action; no equivariance on inhomogeneous Q is asserted. -/
theorem actualBalancedRead_left (W : HAdjoin.Data k Λ) (a : Λ) (z : W.piece 1) :
    actualBalancedRead W (W.i a * z.val) =
      (balanced W).act.L a (actualBalancedRead W z.val) := by
  obtain ⟨u,rfl⟩ := W.degree1.surjective z
  change actualBalancedRead W (W.i a * W.in1 u) =
    W.words.fragment.quotientAction.L a (W.words.π (W.out1 (W.in1 u)))
  calc
    actualBalancedRead W (W.i a * W.in1 u) =
        actualBalancedRead W (W.in1 (W.words.l a u)) :=
      (congrArg (actualBalancedRead W) (W.in1_l a u)).symm
    _ = W.words.π (W.words.l a u) := congrArg W.words.π (W.out1_in1 _)
    _ = W.words.fragment.quotientAction.L a (W.words.π u) :=
      (W.words.fragment.lbar_π a u).symm
    _ = _ := congrArg (W.words.fragment.quotientAction.L a)
      ((congrArg W.words.π (W.out1_in1 u)).symm)

/-- The corresponding original constant right action. -/
theorem actualBalancedRead_right (W : HAdjoin.Data k Λ) (a : Λ) (z : W.piece 1) :
    actualBalancedRead W (z.val * W.i a) =
      (balanced W).act.R a (actualBalancedRead W z.val) := by
  obtain ⟨u,rfl⟩ := W.degree1.surjective z
  change actualBalancedRead W (W.in1 u * W.i a) =
    W.words.fragment.quotientAction.R a (W.words.π (W.out1 (W.in1 u)))
  calc
    actualBalancedRead W (W.in1 u * W.i a) =
        actualBalancedRead W (W.in1 (W.words.r a u)) :=
      (congrArg (actualBalancedRead W) (W.in1_r a u)).symm
    _ = W.words.π (W.words.r a u) := congrArg W.words.π (W.out1_in1 _)
    _ = W.words.fragment.quotientAction.R a (W.words.π u) :=
      (W.words.fragment.rbar_π a u).symm
    _ = _ := congrArg (W.words.fragment.quotientAction.R a)
      ((congrArg W.words.π (W.out1_in1 u)).symm)
end Graded

/-- Left and right mixed terms of gamma for the very same accepted
Choice, on the full original H⁰ arguments with no changed lifts. -/
theorem actual_choice_Taylor_mixed_read (i : A.Unmarked G) (a b c : A₁) :
    letI := A.active
    let W := W₁
    let T := i.transfer
    let E := HHPrimitive.Rebase.sectionZero T.M T.coords
    let t := actualPeifferTaylorChoice i
    let σQ : A₁ →ₗ[k] W.Q := actualUnaryTaylor i
    let B : Letters k T.J →ₗ[k] Letters k T.J →ₗ[k] W.Q := actualCutTaylorLift i
    actualBalancedRead W (σQ a * B (E b) (E c)) =
        (balanced W).act.L (t.σ a) (t.v b c) ∧
    actualBalancedRead W (B (E a) (E b) * σQ c) =
        (balanced W).act.R (t.σ c) (t.v a b) := by
  letI := A.active
  let W := W₁
  let T := i.transfer
  let E := HHPrimitive.Rebase.sectionZero T.M T.coords
  let t := actualPeifferTaylorChoice i
  let σQ : A₁ →ₗ[k] W.Q := actualUnaryTaylor i
  let B : Letters k T.J →ₗ[k] Letters k T.J →ₗ[k] W.Q := actualCutTaylorLift i
  let y : W.piece 1 := ⟨B (E b) (E c),actualCutTaylorLift_mem i (E b) (E c)⟩
  let x : W.piece 1 := ⟨B (E a) (E b),actualCutTaylorLift_mem i (E a) (E b)⟩
  have la : W.i (t.σ a) = σQ a := actual_taylor_sigma_raw i a
  have rc : W.i (t.σ c) = σQ c := actual_taylor_sigma_raw i c
  change actualBalancedRead W (σQ a * y.val) =
      (balanced W).act.L (t.σ a) (t.v b c) ∧
    actualBalancedRead W (x.val * σQ c) =
      (balanced W).act.R (t.σ c) (t.v a b)
  constructor
  · exact (congrArg (fun q => actualBalancedRead W (q * y.val)) la).symm.trans
      ((actualBalancedRead_left W (t.σ a) y).trans
        (congrArg ((balanced W).act.L (t.σ a)) (actual_choice_Taylor₂_read i b c).symm))
  · exact (congrArg (fun q => actualBalancedRead W (x.val * q)) rc).symm.trans
      ((actualBalancedRead_right W (t.σ c) x).trans
        (congrArg ((balanced W).act.R (t.σ c)) (actual_choice_Taylor₂_read i a b).symm))

#print axioms actualBalancedRead_left
#print axioms actualBalancedRead_right
#print axioms actual_choice_Taylor_mixed_read
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.Unmarked
