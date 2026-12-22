import Mathlib.Tactic.Ring

/-! The literal polynomial calculation needed on the fifth mixed wall.
Its premises must subsequently be checked in the actual U/V overlap.
It is neither an identification of that overlap nor a Cartier claim. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable {R : Type u} [CommRing R]

theorem actualSpinPlus_mixed_conormal_algebra (u v z b q H Hinv : R)
    (huv : u*v = 1) (hH : H = 1 + u^2*z) (hY : v^2+z = q*(v^2-b^2))
    (hInv : Hinv*H = 1) :
    IsUnit (v^2-b^2) ∧ z+b^2 = (q-1)*(v^2-b^2) ∧
      Hinv*(z+b^2) - v^2*(q-1) = (q-1)^2*(-Hinv*(v^2-b^2)) := by
  let a := v^2-b^2
  have huv2 : u^2 * v^2 = 1 := by rw [← mul_pow, huv, one_pow]
  have hZ : z+b^2 = (q-1)*a := by
    calc
      _ = (v^2+z)-a := by dsimp [a]; ring
      _ = q*a-a := by rw [show v^2+z=q*a from hY]
      _ = _ := by ring
  have hHu : H = u^2*(q*a) := by
    calc
      _ = 1+u^2*z := hH
      _ = u^2*v^2 + u^2*z := by rw [huv2]
      _ = u^2*(v^2+z) := by ring
      _ = _ := congrArg (fun x => u^2*x) hY
  have hHv : H*v^2 = q*a := by
    calc
      _ = (u^2*v^2)*(q*a) := by rw [hHu]; ring
      _ = _ := by rw [huv2, one_mul]
  have hIa : (Hinv*u^2*q)*a = 1 := by
    calc
      _ = Hinv*H := by rw [hHu]; ring
      _ = _ := hInv
  have hUa : IsUnit a := ⟨⟨a, Hinv*u^2*q, (mul_comm _ _).trans hIa, hIa⟩, rfl⟩
  have hYframe : v^2*(q-1) = Hinv*(q*a)*(q-1) := by
    calc
      _ = (Hinv*H)*(v^2*(q-1)) := by rw [hInv, one_mul]
      _ = Hinv*(H*v^2)*(q-1) := by ring
      _ = _ := by rw [hHv]
  refine ⟨hUa, hZ, ?_⟩
  rw [hZ, hYframe]
  change Hinv*((q-1)*a) - Hinv*(q*a)*(q-1) = (q-1)^2*(-Hinv*a)
  ring

#print axioms actualSpinPlus_mixed_conormal_algebra
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
