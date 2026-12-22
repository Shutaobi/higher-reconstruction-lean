import HigherReconstruction.HRFormsProfiles
import HigherReconstruction.HRFormsDepth

noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 180000
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W r m n l f : ℕ}

variable (T : Series P W) (t : Fin r → ℤ) (h : 0<r)

def pickSlot (n : ℕ) (u : Profiles r f) (i : Fin r) :
    TotalInputs k I W t n i →ₗ[k] (coded T (t-extDegrees u) h).Inputs (extDegrees u) n i :=
  LinearMap.proj (R:=k) (φ:=InputGrade k I W (t i) n) (u.val i).val

def profileRow (n : ℕ) (u : Profiles r f) :
    MultilinearMap k (TotalInputs k I W t n)
      (OutDegree P W ((∑ i, t i)-f) n) :=
  (alignOut P W n (profile_sum t u)).compMultilinearMap
    (((coded T (t-extDegrees u) h).complete (t-extDegrees u) (extDegrees u) n).compLinearMap
      (pickSlot T t h n u))

theorem profile_at (u : Profiles r f) (x : ∀ i, TotalInputs k I W t n i) :
    profileRow T t h n u x =
      alignOut P W n (profile_sum t u)
        ((coded T (t-extDegrees u) h).complete (t-extDegrees u) (extDegrees u) n
          (fun i => x i (u.val i).val)) := rfl

def totalRow (n f : ℕ) :
    MultilinearMap k (TotalInputs k I W t n)
      (OutDegree P W ((∑ i, t i)-f) n) :=
  ∑ u : Profiles r f, profileRow T t h n u

def totalPull (θ : Fin (l+1) → Fin (n+1)) (x : ∀ i, TotalInputs k I W t n i) :
    ∀ i, TotalInputs k I W t l i :=
  fun i a => changeForm (U:=↥(piece k n a)) (V:=↥(piece k l a)) (towerIn k I W (t i-a)) (downIn k I W (t i-a))
    (pullPiece k θ a) (x i a)

theorem profile_pull (θ : Fin (l+1) → Fin (n+1)) (u : Profiles r f)
    (x : ∀ i, TotalInputs k I W t n i) :
    changeForm (U:=Forms k n) (V:=Forms k l) (towerOut P W ((∑ i, t i)-f))
      (downOut P W ((∑ i, t i)-f)) (pull k θ).toLinearMap
      (profileRow T t h n u x) =
    profileRow T t h l u (totalPull t θ x) := by
  rw [profile_at,profile_at,alignOut_pull]
  exact congrArg (alignOut P W l (profile_sum t u))
    ((coded T (t-extDegrees u) h).complete_pull (t-extDegrees u) (extDegrees u)
      θ (fun i => x i (u.val i).val))

#print axioms pickSlot
#print axioms profile_at
#print axioms profile_pull
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
