import HigherReconstruction.HR67OriginalEndFirstArrowLayer
import HigherReconstruction.PeifferStable

/-! The two mixed blocks of the actual first radical jet have zero
semisimple character. This is a lower layer calculation only: it uses
neither the kernel of Corner.read nor the stable first-jet map. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical

private theorem originalMixedRingHom_idempotentComplement {B C : Type}
    [Ring B] [Ring C] (f : B →+* C) (v : B) (hv : v * v = v) :
    f (1 - v) * f v = 0 := by
  have hm : f v * f v = f v :=
    (map_mul f v v).symm.trans (congrArg f hv)
  rw [map_sub f,map_one f,sub_mul,one_mul,hm,sub_self]

private theorem originalMixedRingHom_three_eq_zero {B C : Type}
    [Ring B] [CommRing C] (f : B →+* C) (l z r : B)
    (hz : f l * f r = 0) : f (l * z * r) = 0 := by
  calc
    _ = f (l * z) * f r := map_mul f (l * z) r
    _ = (f l * f z) * f r := congrArg (fun c : C => c * f r) (map_mul f l z)
    _ = (f l * f r) * f z := mul_right_comm (f l) (f z) (f r)
    _ = 0 * f z := congrArg (fun c : C => c * f z) hz
    _ = 0 := zero_mul (f z)

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))

theorem originalEndRadicalSquare_mixedCorners_mem_arrowLayer
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) (z : Q) :
    (1 - q₂ (Standard.C R M).e : Q) * z * q₂ (Standard.C R M).e ∈ D.originalArrowLayer ∧
      q₂ (Standard.C R M).e * z * (1 - q₂ (Standard.C R M).e : Q) ∈ D.originalArrowLayer := by
  let e : Λ := (Standard.C R M).e
  let j : Λ →ₐ[k] Q := q₂
  let v : Q := j e
  let p : Q := 1 - v
  let f : Q →+* (Option Unit → k) := D.radicalSquareRead.toRingHom
  have he : e * e = e := (Standard.C R M).e_idem
  have hv : v * v = v :=
    (map_mul j e e).symm.trans (congrArg j he)
  have hpv : f p * f v = 0 := originalMixedRingHom_idempotentComplement f v hv
  have hvp : f v * f p = 0 := (mul_comm (f v) (f p)).trans hpv
  change f (p * z * v) = 0 ∧ f (v * z * p) = 0
  exact ⟨originalMixedRingHom_three_eq_zero f p z v hpv,
    originalMixedRingHom_three_eq_zero f v z p hvp⟩

#print axioms originalEndRadicalSquare_mixedCorners_mem_arrowLayer
end HigherReconstruction.FiniteQuotient.Recognition
end
