import HigherReconstruction.HRMarkedCFRealDirectionalColumns31

/-! Literal configuration coordinates of the same original factors
are faithful, and the first aerial really is i with zero tangent in
the printed gauge. These are not arbitrary auxiliary charts. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {a m : ℕ}
set_option maxHeartbeats 850000

theorem cfRealFactorPoint_injective31 (B : Factor a m) :
    Function.Injective (cfRealFactorPoint31 (K:=K) B) := by
  intro x y e
  cases B with
  | ground => exact @Subsingleton.elim (PUnit.{z+1}) inferInstance x y
  | graph G =>
    apply Subtype.ext
    funext j
    cases j with
    | inl j =>
      rcases j with ⟨i,c⟩
      have h := congrFun e (.inl i.succ)
      cases c with
      | false => exact congrArg Prod.fst h
      | true => exact congrArg Prod.snd h
    | inr j => exact congrArg Prod.fst (congrFun e (.inr j))

theorem cfRealFactorFirstAirDirectional31 (B : Factor a m) (ha : 0<a)
    (x : B.X (K:=K)) (j : Option B.Axis) :
    cfRealFactorDirectionalPair31 B x j (.inl ⟨0,ha⟩) = (((0,1),0) : CFRealPointDirection31 K) := by
  cases B with
  | ground => omega
  | graph G => cases j <;> rfl

#print axioms cfRealFactorPoint_injective31
#print axioms cfRealFactorFirstAirDirectional31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
