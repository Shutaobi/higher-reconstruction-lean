import HigherReconstruction.GZEndAugmented
import HigherReconstruction.PeifferStable

/-! A zero surviving coordinate of the actual End augmentation can be
represented in the actual End radical after subtracting the free
scalar. The original Corner.read does not change. This is the forward
representative calculation before any character is descended. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

theorem originalEndSurvivingCoordinate_zero_radicalRepresentative
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    (x : Λ) (hx : D.π x (some ()) = 0) :
    x - (D.π x none) • (Standard.C R M).e ∈ radical Λ ∧
      q₀ (x - (D.π x none) • (Standard.C R M).e) = q₀ x := by
  let e : Λ := (Standard.C R M).e
  let c : k := D.π x none
  let w : Λ := x - c • e
  let f : Λ →ₐ[k] A₀ := q₀
  change w ∈ radical Λ ∧ f w = f x
  have he : D.π e = (Pi.single (none : Option Unit) (1 : k) : Option Unit → k) := by
    change D.π ((Standard.C R M).data k).e = _
    rw [← D.free]
    refine (D.section_law _).trans ?_
    funext i
    cases i with
    | none => simp
    | some i => cases i; simp
  constructor
  · rw [← D.kernel]
    change D.π w = 0
    calc
      _ = D.π x - c • D.π e :=
        (map_sub D.π x (c • e)).trans
          (congrArg (fun y : Option Unit → k => D.π x - y) (map_smul D.π c e))
      _ = D.π x - c • (Pi.single (none : Option Unit) (1 : k) : Option Unit → k) :=
        congrArg (fun y : Option Unit → k => D.π x - c • y) he
      _ = 0 := by
        funext i
        cases i with
        | none => simp [c]
        | some i => cases i; simp [hx]
  · have hz : f e = 0 := ((Standard.C R M).laws k).kills
    calc
      f w = f x - f (c • e) := map_sub f x (c • e)
      _ = f x - c • f e := congrArg (fun y : A₀ => f x - y) (map_smul f c e)
      _ = f x := by rw [hz,smul_zero,sub_zero]

#print axioms originalEndSurvivingCoordinate_zero_radicalRepresentative
end HigherReconstruction.FiniteQuotient.Recognition
end
