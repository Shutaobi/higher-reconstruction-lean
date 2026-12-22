import HigherReconstruction.DiagonalBRTVBoundedHomSquare

/-!
# Signed Leibniz and associativity on the same actual homogeneous maps

The only regrading is along proven integer equalities. In the Leibniz
equation the sign is the degree q of the left (outer) map.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

universe u
variable {R : Type u} [CommRing R]
variable {A B C D : BoundedCoh R}

theorem degreeSign_add (p q : ℤ) : degreeSign R (p+q) = degreeSign R q * degreeSign R p := by
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have h : (p+q) % 2 = 0 := by rw [Int.add_emod, hp, hq]; decide
    simp [degreeSign, hp, hq, h]
  · have hq' : q % 2 = 1 := by omega
    have h : (p+q) % 2 ≠ 0 := by rw [Int.add_emod, hp, hq']; decide
    simp [degreeSign, hp, hq, h]
  · have hp' : p % 2 = 1 := by omega
    have h : (p+q) % 2 ≠ 0 := by rw [Int.add_emod, hp', hq]; decide
    simp [degreeSign, hp, hq, h]
  · have hp' : p % 2 = 1 := by omega
    have hq' : q % 2 = 1 := by omega
    have h : (p+q) % 2 = 0 := by rw [Int.add_emod, hp', hq']; decide
    simp [degreeSign, hp, hq, h]

theorem compDegree (i p q : ℤ) : target (target i p) q = target i (p+q) := by
  simp only [target_eq, Int.add_assoc]

def regrade {p q : ℤ} (h : p = q) (f : Homogeneous A B p) : Homogeneous A B q :=
  fun i => (castComponent B (congrArg (target i) h)).comp (f i)

theorem regrade_eval {p q : ℤ} (h : p = q) (f : Homogeneous A B p)
    (i : ℤ) (x : A.cochain.X i) :
    regrade h f i x = castComponent B (congrArg (target i) h) (f i x) := rfl

theorem compose_eval {p q : ℤ} (g : Homogeneous B C q) (f : Homogeneous A B p)
    (i : ℤ) (x : A.cochain.X i) :
    compose g f i x = castComponent C (compDegree i p q) (g (target i p) (f i x)) := rfl

theorem compose_assoc {p q r : ℤ} (h : Homogeneous C D r) (g : Homogeneous B C q)
    (f : Homogeneous A B p) :
    compose h (compose g f) =
      regrade (show p+(q+r) = (p+q)+r by omega) (compose (compose h g) f) := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval, regrade_eval, homogeneous_cast, castComponent_trans]

theorem delta_compose {p q : ℤ} (g : Homogeneous B C q) (f : Homogeneous A B p) :
    delta (p+q) (compose g f) =
      regrade (show p+(q+1) = (p+q)+1 by omega) (compose (delta q g) f) +
        degreeSign R q • regrade (show (p+1)+q = (p+q)+1 by omega) (compose g (delta p f)) := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [delta_eval, compose_eval, regrade_eval, Pi.add_apply, LinearMap.add_apply,
    Pi.smul_apply, LinearMap.smul_apply, map_sub, map_smul, castComponent_d,
    homogeneous_cast, castComponent_trans, degreeSign_add, smul_sub, smul_smul]
  abel

#print axioms degreeSign_add
#print axioms regrade_eval
#print axioms compose_eval
#print axioms compose_assoc
#print axioms delta_compose

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
