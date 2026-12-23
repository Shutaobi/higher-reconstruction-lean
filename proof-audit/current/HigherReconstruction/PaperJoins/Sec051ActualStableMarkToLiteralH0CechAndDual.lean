import HigherReconstruction.PaperJoins.Sec051ActualStableMarkToLiteralH0CechLayers

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open FiniteQuotient FiniteQuotient.Standard CechSupport
attribute [local instance] cechKModule51
universe u

section Fractions
variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    {B C : Type u} [Ring B] [Algebra R B] [Ring C] [Algebra R C]

/-- The displayed equality is a named proposition solely to keep elaboration
of the stable specialization from reducing the two physical quotient rings. -/
def dualFractionSandwichAt51 (t : R) (back : C → B)
    (E : originalCechOmega51 k R B t →ₗ[k] originalCechOmega51 k R C t)
    (a b : C) (w : originalCechOmega51 k R B t) : Prop :=
  E (cechDualAct51 k R B t
    ((LinearMap.mulLeft R (back b)).comp (LinearMap.mulRight R (back a))) w) =
  cechDualAct51 k R C t ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) (E w)

private theorem dualFractionSandwichOfLayers51 (t : R) (back : C → B)
    (E : originalCechOmega51 k R B t →ₗ[k] originalCechOmega51 k R C t)
    (hm : ∀ x y : C, back (x*y) = back x * back y)
    (read : ∀ (w₀ : originalCechOmega51 k R B t) (n : ℕ) (y : C),
      E w₀ (Loc.layer t C n y) = w₀ (Loc.layer t B n (back y)))
    (a b : C) (w : originalCechOmega51 k R B t) :
    dualFractionSandwichAt51 k R t back E a b w := by
  let pre : Module.End R B :=
    (LinearMap.mulLeft R (back b)).comp (LinearMap.mulRight R (back a))
  let post : Module.End R C := (LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)
  have numer (y : C) : pre (back y) = back (post y) := by
    change back b * (back y * back a) = back (b * (y*a))
    rw [hm b (y*a),hm y a]
  change E (cechDualAct51 k R B t pre w) = cechDualAct51 k R C t post (E w)
  apply LinearMap.ext
  intro z
  obtain ⟨n,y,rfl⟩ := Loc.rep t C z
  calc
    _ = (cechDualAct51 k R B t pre w) (Loc.layer t B n (back y)) :=
      read (cechDualAct51 k R B t pre w) n y
    _ = w (Loc.layer t B n (pre (back y))) :=
      congrArg w (Loc.onH_layer t B pre n (back y))
    _ = w (Loc.layer t B n (back (post y))) :=
      congrArg (fun d => w (Loc.layer t B n d)) (numer y)
    _ = (E w) (Loc.layer t C n (post y)) := (read w n (post y)).symm
    _ = (E w) (Loc.onH t C post (Loc.layer t C n y)) :=
      congrArg (E w) (Loc.onH_layer t C post n y).symm
end Fractions

section Original
variable (k : Type u) [Field k] {R M : Type u} [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- Both actions on the same denominator, using exactly the inverse of the
original ordinary mark. The body has no fraction induction on physical types. -/
theorem originalStableToH0Dual_both51 (t : R) (a b : (Standard.C R M).A k)
    (w : originalCechOmega51 k R (Stable R M) t) :
    dualFractionSandwichAt51 k R (B:=Stable R M) (C:=(Standard.C R M).A k) t
      (fun y => (Standard.actual (T:=R) (M:=M) k).symm y)
      (originalStableToH0Dual51 (R:=R) (M:=M) k t).toLinearMap a b w :=
  dualFractionSandwichOfLayers51 k R (B:=Stable R M) (C:=(Standard.C R M).A k) t
    (fun y => (Standard.actual (T:=R) (M:=M) k).symm y)
    (originalStableToH0Dual51 (R:=R) (M:=M) k t).toLinearMap
    (fun x y => (Standard.actual (T:=R) (M:=M) k).symm.map_mul x y)
    (originalStableToH0Dual_layer51 (R:=R) (M:=M) k t) a b w

#print axioms originalStableToH0Dual_both51
end Original
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
