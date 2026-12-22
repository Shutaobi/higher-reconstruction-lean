import HigherReconstruction.DiagonalBRTVActualKoszulGoodTruncQuot31

/-! Same actual K(P,F) on the quotient. The two generator laws
descend using the genuine surjective graded quotient and the
native signed degree transports, not by setting h to zero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (X : KoszulBounded31 F) (a : ℤ)
set_option maxRecDepth 4300

private theorem actualKoszulGoodTruncD_onQuot31 (i : ℤ) (x : X.base.cochain.X i) :
    (actualKoszulGoodTruncBase31 X a).cochain.d i ((actualKoszulGoodTruncChain31 X a).app i x) =
      (actualKoszulGoodTruncChain31 X a).app (i+1) (X.base.cochain.d i x) := rfl

private theorem actualKoszulGoodTruncCast_onQuot31 {i j : ℤ} (e : i = j)
    (x : X.base.cochain.X i) :
    castComponent (actualKoszulGoodTruncBase31 X a) e ((actualKoszulGoodTruncChain31 X a).app i x) =
      (actualKoszulGoodTruncChain31 X a).app j (castComponent X.base e x) := by
  cases e
  rfl

theorem actualKoszulGoodTruncHSquare_onQuot31 (i : ℤ) (x : X.base.cochain.X i) :
    compose (actualKoszulGoodTruncH31 X a) (actualKoszulGoodTruncH31 X a) i
        ((actualKoszulGoodTruncChain31 X a).app i x) =
      (actualKoszulGoodTruncChain31 X a).app (target i ((-1:ℤ)+(-1)))
        (compose X.action.h X.action.h i x) := by
  simp only [compose_eval,actualKoszulGoodTruncH_onQuot31,actualKoszulGoodTruncCast_onQuot31]

theorem actualKoszulGoodTruncDelta_onQuot31 (i : ℤ) (x : X.base.cochain.X i) :
    delta (-1) (actualKoszulGoodTruncH31 X a) i ((actualKoszulGoodTruncChain31 X a).app i x) =
      (actualKoszulGoodTruncChain31 X a).app (target i ((-1:ℤ)+1))
        (delta (-1) X.action.h i x) := by
  simp only [delta_eval,actualKoszulGoodTruncH_onQuot31,actualKoszulGoodTruncD_onQuot31,
    actualKoszulGoodTruncCast_onQuot31,map_sub,map_smul]

def actualKoszulGoodTruncAction31 : Fibre.KoszulGradedAction31 (actualKoszulGoodTruncBase31 X a) F where
  h := actualKoszulGoodTruncH31 X a
  hsq := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.base.cochain a i z
    change compose (actualKoszulGoodTruncH31 X a) (actualKoszulGoodTruncH31 X a) i
      ((actualKoszulGoodTruncChain31 X a).app i x) = 0
    have h : compose X.action.h X.action.h i x = 0 :=
      congrArg (fun f : Homogeneous X.base X.base ((-1:ℤ)+(-1)) => f i x) X.action.hsq
    rw [actualKoszulGoodTruncHSquare_onQuot31,h,map_zero]
  dh := by
    funext i
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := nativeGoodTruncProj_surj31 X.base.cochain a i z
    change delta (-1) (actualKoszulGoodTruncH31 X a) i ((actualKoszulGoodTruncChain31 X a).app i x) =
      F • ((actualKoszulGoodTruncChain31 X a).app (target i ((-1:ℤ)+1)) x)
    have h : delta (-1) X.action.h i x = F • x :=
      congrArg (fun f : Homogeneous X.base X.base 0 => f i x) X.action.dh
    rw [actualKoszulGoodTruncDelta_onQuot31,h,map_smul]

def actualKoszulGoodTrunc31 : KoszulBounded31 F :=
  ⟨actualKoszulGoodTruncBase31 X a,actualKoszulGoodTruncAction31 X a⟩

def actualKoszulGoodTruncProj31 : X ⟶ actualKoszulGoodTrunc31 X a :=
  ⟨actualKoszulGoodTruncChain31 X a,
    fun i x => (actualKoszulGoodTruncH_onQuot31 X a i x).symm⟩

#print axioms actualKoszulGoodTruncHSquare_onQuot31
#print axioms actualKoszulGoodTruncDelta_onQuot31
#print axioms actualKoszulGoodTruncAction31
#print axioms actualKoszulGoodTruncProj31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
