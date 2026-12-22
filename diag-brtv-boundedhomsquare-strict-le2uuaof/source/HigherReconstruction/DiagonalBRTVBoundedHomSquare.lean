import HigherReconstruction.DiagonalBRTVBoundedHom

/-!
# Square of the actual homogeneous Hom differential

Transport only integer degree indices of the existing finite complexes.
The two inner terms cancel with the actual Koszul sign; the two end
terms vanish by the existing differentials of A and B.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh

open DiagonalTower (Cochain)

universe u
variable {R : Type u} [CommRing R]

theorem castComponent_trans (X : BoundedCoh R) {i j z : ℤ}
    (h : i = j) (l : j = z) (x : X.cochain.X i) :
    castComponent X l (castComponent X h x) = castComponent X (h.trans l) x := by
  cases h
  cases l
  rfl

theorem castComponent_d (X : BoundedCoh R) {i j : ℤ} (h : i = j) (x : X.cochain.X i) :
    X.cochain.d j (castComponent X h x) =
      castComponent X (congrArg (fun n : ℤ => n+1) h) (X.cochain.d i x) := by
  cases h
  rfl

theorem homogeneous_cast {X Y : BoundedCoh R} {q i j : ℤ}
    (g : Homogeneous X Y q) (h : i = j) (x : X.cochain.X i) :
    g j (castComponent X h x) =
      castComponent Y (congrArg (fun n : ℤ => target n q) h) (g i x) := by
  cases h
  rfl

def degreeSign (R : Type u) [CommRing R] (q : ℤ) : R :=
  if q % 2 = 0 then 1 else -1

theorem degreeSign_succ (q : ℤ) : degreeSign R (q+1) = -degreeSign R q := by
  by_cases h : q % 2 = 0
  · have h' : (q+1) % 2 ≠ 0 := by omega
    unfold degreeSign
    rw [if_neg h', if_pos h]
  · have h' : (q+1) % 2 = 0 := by omega
    unfold degreeSign
    rw [if_pos h', if_neg h, neg_neg]

theorem postDegree (i q : ℤ) : target i q + 1 = target i (q+1) := by
  simp only [target_eq, Int.add_assoc]

theorem preDegree (i q : ℤ) : target (i+1) q = target i (q+1) := by
  simp only [target_eq]
  omega

variable {A B : BoundedCoh R}

theorem delta_eval (q : ℤ) (g : Homogeneous A B q) (i : ℤ) (x : A.cochain.X i) :
    delta q g i x =
      castComponent B (postDegree i q) (B.cochain.d (target i q) (g i x)) -
      degreeSign R q • castComponent B (preDegree i q) (g (i+1) (A.cochain.d i x)) := rfl

theorem delta_square (q : ℤ) (g : Homogeneous A B q) :
    delta (q+1) (delta q g) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  change delta (q+1) (delta q g) i x = 0
  simp only [delta_eval, map_sub, map_smul, map_neg, castComponent_d, castComponent_trans,
    Cochain.dd, map_zero, smul_zero, zero_sub, sub_zero, degreeSign_succ, neg_smul, sub_self]

#print axioms castComponent_trans
#print axioms castComponent_d
#print axioms homogeneous_cast
#print axioms degreeSign_succ
#print axioms delta_eval
#print axioms delta_square

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
