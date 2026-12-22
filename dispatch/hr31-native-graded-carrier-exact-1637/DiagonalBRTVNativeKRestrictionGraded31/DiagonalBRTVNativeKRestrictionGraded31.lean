import HigherReconstruction.DiagonalBRTVNativeKRestriction31
import HigherReconstruction.DiagonalBRTVBoundedHomUnit

/-! The exact homogeneous maps and their actual signed commutator
under π-restriction. These are the grading and action equations for
the h=0 part of the native source over K(P,F). -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A B C : BoundedCoh R}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def restrictNativeHomogeneous31 {q : ℤ} (f : Homogeneous A B q) :
    Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s B) q :=
  fun i => restrictNativeMap31 s (M:=A.cochain.X i) (N:=B.cochain.X (target i q)) (f i)

theorem restrictNativeHomogeneous_apply31 {q : ℤ} (f : Homogeneous A B q)
    (i : ℤ) (x : A.cochain.X i) : restrictNativeHomogeneous31 s f i x = f i x := rfl

theorem restrictNativeCast_apply31 (A : BoundedCoh R) {i j : ℤ} (p : i=j) (x : A.cochain.X i) :
    castComponent (restrictNativeBounded31 s A) p x = castComponent A p x := by
  cases p
  rfl

theorem restrictNativeHomogeneous_id31 (A : BoundedCoh R) :
    restrictNativeHomogeneous31 s (idHom A) = idHom (restrictNativeBounded31 s A) := by
  funext i
  apply LinearMap.ext
  intro x
  rfl

theorem restrictNativeHomogeneous_comp31 {p q : ℤ}
    (g : Homogeneous B C q) (f : Homogeneous A B p) :
    restrictNativeHomogeneous31 s (compose g f) =
      compose (restrictNativeHomogeneous31 s g) (restrictNativeHomogeneous31 s f) := by
  funext i
  apply LinearMap.ext
  intro x
  change compose g f i x = compose (restrictNativeHomogeneous31 s g) (restrictNativeHomogeneous31 s f) i x
  rw [compose_eval,compose_eval,restrictNativeHomogeneous_apply31,restrictNativeHomogeneous_apply31]
  exact (restrictNativeCast_apply31 s C _ _).symm

theorem restrictNativeDegreeSign31 (q : ℤ) :
    s.π (degreeSign (P k I) q) = degreeSign R q := by
  unfold degreeSign
  by_cases h : q%2=0
  · rw [if_pos h,if_pos h,map_one]
  · rw [if_neg h,if_neg h,map_neg,map_one]

theorem restrictNativeHomogeneous_delta31 (q : ℤ) (f : Homogeneous A B q) :
    restrictNativeHomogeneous31 s (delta q f) = delta q (restrictNativeHomogeneous31 s f) := by
  funext i
  apply LinearMap.ext
  intro x
  change delta q f i x = delta q (restrictNativeHomogeneous31 s f) i x
  rw [delta_eval,delta_eval]
  change
    castComponent B (postDegree i q) (B.cochain.d (target i q) (f i x)) -
      degreeSign R q • castComponent B (preDegree i q) (f (i+1) (A.cochain.d i x)) =
    (show B.cochain.X (target i (q+1)) from
      castComponent (restrictNativeBounded31 s B) (postDegree i q) (B.cochain.d (target i q) (f i x))) -
      s.π (degreeSign (P k I) q) •
        (show B.cochain.X (target i (q+1)) from
          castComponent (restrictNativeBounded31 s B) (preDegree i q) (f (i+1) (A.cochain.d i x)))
  rw [restrictNativeCast_apply31,restrictNativeCast_apply31,restrictNativeDegreeSign31]

/-- The two Koszul generator identities on the actual graded Hom.
For P-perfect source terms this is the strict affine input of BRTV;
no perfection assertion for all restricted terms is folded into it. -/
structure KoszulGradedAction31 (A : BoundedCoh (P k I)) (F : P k I) where
  h : Homogeneous A A (-1)
  hsq : compose h h = 0
  dh : (show Homogeneous A A 0 from delta (-1) h) = F • idHom A

def restrictNativeKoszulAction31 (A : BoundedCoh R) :
    KoszulGradedAction31 (restrictNativeBounded31 s A) F where
  h := 0
  hsq := by
    funext i
    apply LinearMap.ext
    intro x
    rw [compose_eval]
    simp only [Pi.zero_apply,LinearMap.zero_apply,map_zero]
  dh := by
    have h0 : delta (-1) (0 : Homogeneous (restrictNativeBounded31 s A)
          (restrictNativeBounded31 s A) (-1)) = 0 :=
      map_zero (differential (A:=restrictNativeBounded31 s A) (B:=restrictNativeBounded31 s A) (-1))
    funext i
    apply LinearMap.ext
    intro x
    change (show Homogeneous (restrictNativeBounded31 s A) (restrictNativeBounded31 s A) 0
      from delta (-1) (0 : Homogeneous (restrictNativeBounded31 s A)
        (restrictNativeBounded31 s A) (-1))) i x = F • x
    rw [restrictNativeF_acts_zero31 s A i x]
    exact congrArg (fun g : Homogeneous (restrictNativeBounded31 s A)
      (restrictNativeBounded31 s A) ((-1:ℤ)+1) => g i x) h0

#print axioms restrictNativeHomogeneous_apply31
#print axioms restrictNativeCast_apply31
#print axioms restrictNativeHomogeneous_id31
#print axioms restrictNativeHomogeneous_comp31
#print axioms restrictNativeDegreeSign31
#print axioms restrictNativeHomogeneous_delta31
#print axioms restrictNativeKoszulAction31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
