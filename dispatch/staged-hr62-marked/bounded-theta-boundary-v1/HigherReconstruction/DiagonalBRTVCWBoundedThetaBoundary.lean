import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import HigherReconstruction.DiagonalBRTVSYStalkClosedSmall

/-! The first normalized Chen--Wang differential on an actual native
degree -1 R-linear homotopy. At arity zero its internal part is the
graded Hom boundary. At arity one the exterior part is the negative of
the literal commutator and vanishes by R-linearity. This leaf does not
assume a Yoneda H^0 category, use a stalk window, or construct the full
all-arity differential. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedThetaBoundary
open DiagonalTower (Chain)
open BoundedCoh (Homogeneous target target_eq castComponent delta)

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem negPost (i : ℤ) : target i (-1) + 1 = i := by
  rw [target_eq]
  omega

private theorem negPre (i : ℤ) : target (i+1) (-1) = i := by
  rw [target_eq]
  omega

/-- The actual arity-zero part of the Yoneda differential, on the
arity-zero inclusion of a degree -1 homogeneous R-linear map. -/
def thetaNegIn (g : Homogeneous A B (-1)) (i : ℤ) :
    Row k (A.term i) (B.term i) 0 :=
  (atZero k (M:=B.term (target i (-1))) (N:=B.term i)
      ((castComponent B (negPost i)).comp (B.cochain.d (target i (-1))))).comp
    (atZero k (M:=A.term i) (N:=B.term (target i (-1))) (g i)) +
  (atZero k (M:=A.term (i+1)) (N:=B.term i)
      ((castComponent B (negPre i)).comp (g (i+1)))).comp
    (atZero k (M:=A.term i) (N:=A.term (i+1)) (A.cochain.d i))

/-- The actual one-letter exterior face, with the sign at total degree
-1. The target has degree i-1 after taking the differential. -/
def thetaNegEx (g : Homogeneous A B (-1)) (i : ℤ) :
    stage k (A.term i) 1 →ₗ[k] stage k (B.term (target i (-1))) 0 :=
  -face k (M:=A.term i) (N:=B.term (target i (-1)))
    (atZero k (M:=A.term i) (N:=B.term (target i (-1))) (g i))

theorem thetaNegIn_same (g : Homogeneous A B (-1)) (i : ℤ) :
    atZero k (M:=A.term i) (N:=B.term i) (delta (-1) g i) =
      thetaNegIn k (A:=A) (B:=B) g i := by
  apply LinearMap.ext
  intro x
  change
    (castComponent B (negPost i)) (B.cochain.d (target i (-1)) (g i x)) -
        (-1 : R) • (castComponent B (negPre i)) (g (i+1) (A.cochain.d i x)) =
      (castComponent B (negPost i)) (B.cochain.d (target i (-1)) (g i x)) +
        (castComponent B (negPre i)) (g (i+1) (A.cochain.d i x))
  rw [neg_one_smul, sub_neg_eq_add]

theorem thetaNegEx_zero (g : Homogeneous A B (-1)) (i : ℤ) :
    thetaNegEx k (A:=A) (B:=B) g i = 0 := by
  unfold thetaNegEx
  rw [first_closed k (M:=A.term i) (N:=B.term (target i (-1))) (g i), neg_zero]

/-- A boundary between two actual native maps has these precise
normalized zero- and one-arity components. -/
theorem theta_native_homotopy_boundary (f g : Chain A.cochain B.cochain)
    (h : Homogeneous A B (-1)) (hh : delta (-1) h = f.app - g.app) (i : ℤ) :
    (atZero k (M:=A.term i) (N:=B.term i) (f.app i) -
      atZero k (M:=A.term i) (N:=B.term i) (g.app i)) =
        thetaNegIn k (A:=A) (B:=B) h i ∧
      thetaNegEx k (A:=A) (B:=B) h i = 0 := by
  refine ⟨?_, thetaNegEx_zero k (A:=A) (B:=B) h i⟩
  calc
    _ = atZero k (M:=A.term i) (N:=B.term i) (f.app i - g.app i) :=
      (map_sub (atZero k (M:=A.term i) (N:=B.term i)) _ _).symm
    _ = atZero k (M:=A.term i) (N:=B.term i) (delta (-1) h i) := by
      apply congrArg (atZero k (M:=A.term i) (N:=B.term i))
      exact (congrArg (fun a : Homogeneous A B 0 => a i) hh).symm
    _ = thetaNegIn k (A:=A) (B:=B) h i := thetaNegIn_same k (A:=A) (B:=B) h i

#print axioms thetaNegIn_same
#print axioms thetaNegEx_zero
#print axioms theta_native_homotopy_boundary
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedThetaBoundary
end
