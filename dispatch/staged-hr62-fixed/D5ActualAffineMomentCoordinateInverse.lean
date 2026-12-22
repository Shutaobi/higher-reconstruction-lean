import HigherReconstruction.D5GeoFunctorial
import Mathlib.Tactic.Ring

/-! The fixed ordered D5 moment coordinates are a genuine linear
coordinate system once 2 is invertible. No outer diagram
symmetry is used to solve for the original five coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl
universe u v
variable {R : Type u} [CommRing R]

def actualD5SimpleMomentInverse (half : R) (z : Vec R) : Vec R :=
  ![z 0+z 1+z 2+half*(z 3+z 4), z 1+z 2+half*(z 3+z 4), z 2+half*(z 3+z 4),
    half*(z 3+z 4), half*(z 4-z 3)]

theorem actualD5SimpleMomentInverse_map {S : Type v} [CommRing S] (f : R →+* S) (half : R) (z : Vec R) :
    f ∘ actualD5SimpleMomentInverse half z = actualD5SimpleMomentInverse (f half) (f ∘ z) := by
  funext j
  fin_cases j <;> simp [actualD5SimpleMomentInverse, Function.comp_apply]

theorem actualD5SimpleMomentInverse_after_moment (half : R) (h : half + half = 1) (z : Vec R) :
    actualD5SimpleMomentInverse half (momentE z) = z := by
  have hp : half * (momentE z 3 + momentE z 4) = z 3 := by
    calc
      _ = (half + half) * z 3 := by simp [momentE]; ring
      _ = _ := by rw [h, one_mul]
  have hn : half * (momentE z 4 - momentE z 3) = z 4 := by
    calc
      _ = (half + half) * z 4 := by simp [momentE]; ring
      _ = _ := by rw [h, one_mul]
  funext j
  fin_cases j <;> simp [actualD5SimpleMomentInverse, hp, hn] <;> simp [momentE] <;> ring

theorem actualD5Moment_after_simpleMomentInverse (half : R) (h : half + half = 1) (z : Vec R) :
    momentE (actualD5SimpleMomentInverse half z) = z := by
  funext j
  fin_cases j
  · simp [momentE, actualD5SimpleMomentInverse]
  · simp [momentE, actualD5SimpleMomentInverse]
  · simp [momentE, actualD5SimpleMomentInverse]
  · calc
      _ = (half + half) * z 3 := by simp [momentE, actualD5SimpleMomentInverse]; ring
      _ = _ := by rw [h, one_mul]
  · calc
      _ = (half + half) * z 4 := by simp [momentE, actualD5SimpleMomentInverse]; ring
      _ = _ := by rw [h, one_mul]

#print axioms actualD5SimpleMomentInverse_map
#print axioms actualD5SimpleMomentInverse_after_moment
#print axioms actualD5Moment_after_simpleMomentInverse
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
end
