import HigherReconstruction.PCBarFirstJets
noncomputable section
namespace HigherReconstruction.PCTensor.Words
open HAdjoin CompletedBarUnitInsertion CompletedBarUnitLimit CompletedBarAdicTower
open CompletedBarAdicProducts CompletedBarBirthLimit CompletedBarAugmentedCone
open PCTensor.Faces PCTensor.Bar
open scoped TensorProduct Classical
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
variable {k R Λ : Type u} [Field k] [CommRing R] [Algebra k R] [Ring Λ] [Algebra k Λ]
    [Algebra R Λ] [IsScalarTower k R Λ] (X : Data k Λ) (I : Ideal R)

def initialAction (a : Λ) : Module.End R (N R X) :=
  ((LinearMap.mulLeft R a).comp (left R X).subtype).codRestrict (left R X) fun y => by
    change (a*y.val)*X.e = a*y.val
    rw [mul_assoc,fixesL]

def leftOrdinary (a : Λ) : ∀ n, Module.End k (Append.Term Λ (Two k R (N R X) (M R X)) n)
  | 0 => (LinearMap.mulLeft R a).restrictScalars k
  | n+1 => First.ordinary (initialAction X a) n

def leftCompleted (a : Λ) : ∀ n, Module.End k (Append.Term Λ (TwoK k R (N R X) (M R X) I) n)
  | 0 => (LinearMap.mulLeft R a).restrictScalars k
  | n+1 => First.completed I (initialAction X a) n

theorem left_right (a b : Λ) (n : ℕ) (x : Append.Term Λ (TwoK k R (N R X) (M R X) I) n) :
    leftCompleted X I a n (rightCompleted X I b n x) =
      rightCompleted X I b n (leftCompleted X I a n x) := by
  cases n with
  | zero =>
    change Λ at x
    change a*((x:Λ)*b) = (a*x)*b
    exact (mul_assoc a x b).symm
  | succ n => exact First.commute I (initialAction X a) (terminalAction X b) n x

theorem left_continuous (a : Λ) (q : ℕ) :
    @Continuous _ _ (fieldTop k R (N R X) (M R X) I q) (fieldTop k R (N R X) (M R X) I q)
      (leftCompleted X I a (q+1)) :=
  First.completed_continuous I (initialAction X a) q

theorem left_augmentation [IsAdicComplete I Λ] (a : Λ) (x : TwoK k R (N R X) (M R X) I 0) :
    Pairing.extended k I (pairing R X) (leftCompleted X I a 1 x) =
      a * Pairing.extended k I (pairing R X) x := by
  let f := initialAction (R:=R) X a
  let g := LinearMap.mulLeft R a
  apply (completeAugmentation k R Λ I).injective
  apply Subtype.ext
  funext n
  change moduleMk k R Λ I n (Pairing.extended k I (pairing R X) (First.completed I f 0 x)) =
    moduleMk k R Λ I n (g (Pairing.extended k I (pairing R X) x))
  rw [Pairing.extended_jet,First.completed_jet,← Outer.stageMap_mk,Pairing.extended_jet]
  let t := (twoEquiv k R (N R X) (M R X) I 0 x).val n
  change Pairing.reduced k I (pairing R X) n (First.stageTwo I f 0 n t) =
    Outer.stageMap (k:=k) I g n (Pairing.reduced k I (pairing R X) n t)
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul x y =>
    obtain ⟨u,rfl⟩ := moduleMk_surj k R (N R X) I n x
    obtain ⟨v,rfl⟩ := moduleMk_surj k R (M R X) I n y
    change Pairing.reduced k I (pairing R X) n
      (Outer.stageMap (k:=k) I f n (moduleMk k R (N R X) I n u) ⊗ₜ[k]
        moduleMk k R (M R X) I n v) = _
    rw [Outer.stageMap_mk,Pairing.reduced_tmul,Pairing.reduced_tmul,Outer.stageMap_mk]
    exact congrArg (moduleMk k R Λ I n) (mul_assoc a u.val v.val)

#print axioms left_right
#print axioms left_continuous
#print axioms left_augmentation
end HigherReconstruction.PCTensor.Words

