import HigherReconstruction.HHAngularGraphGround

/-! The literal rational first jet of the CF angle one-form, before
integration. Its two direction-slot derivatives are symmetric. The
cleared-denominator identity is exact, not a numerical approximation. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] {b m : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 135000

def cfArgArea31 (x h : K × K) : K := x.1*h.2-x.2*h.1

def cfArgRadiusDirection31 (x h : K × K) : K := 2*(x.1*h.1+x.2*h.2)

def cfArgFirstJet31 (x v h : K × K) : K :=
  (cfArgArea31 v h * radius x - cfArgArea31 x h * cfArgRadiusDirection31 x v) / (radius x)^2

theorem cfArg_clearedFirstJet31 (x v h : K × K) (t : K) :
    cfArgArea31 (x+t • v) h * radius x - cfArgArea31 x h * radius (x+t • v) =
      t*(cfArgArea31 v h * radius x - cfArgArea31 x h * cfArgRadiusDirection31 x v) -
        t^2*cfArgArea31 x h * radius v := by
  simp only [cfArgArea31,radius,cfArgRadiusDirection31,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem cfArgFirstJet_symm31 (x v h : K × K) :
    cfArgFirstJet31 x v h = cfArgFirstJet31 x h v := by
  unfold cfArgFirstJet31 cfArgArea31 cfArgRadiusDirection31 radius
  congr 1
  ring

theorem cfAerial_move31 (x h : Chart K b m) (t : K) (i : Fin (b+1)) :
    aerial (x+t • h) i = aerial x i + t • speed h i := by
  cases i using Fin.cases with
  | zero =>
    change ((0:K),1) = (0+t*0,1+t*0)
    simp
  | succ i => rfl

theorem cfPoint_move31 (x h : Chart K b m) (t : K) (j : Vertex b m) :
    point (x+t • h) j = point x j + t • tangent h j := by
  cases j with
  | inl i => exact cfAerial_move31 x h t i
  | inr j =>
    change (x (.inr j)+t*h (.inr j),0) = (x (.inr j)+t*h (.inr j),0+t*0)
    simp

theorem cfBar_move31 (x h : K × K) (t : K) :
    bar (x+t • h) = bar x + t • bar h := by
  apply Prod.ext
  · rfl
  · change -(x.2+t*h.2) = -x.2+t*(-h.2)
    ring

theorem cfOriginalDirectVector_move31 (x h : Chart K b m) (t : K) (i : Fin (b+1)) (j : Vertex b m) :
    point (x+t • h) j - aerial (x+t • h) i =
      (point x j - aerial x i) + t • (tangent h j - speed h i) := by
  rw [cfPoint_move31,cfAerial_move31,smul_sub]
  abel

theorem cfOriginalReflectedVector_move31 (x h : Chart K b m) (t : K) (i : Fin (b+1)) (j : Vertex b m) :
    point (x+t • h) j - bar (aerial (x+t • h) i) =
      (point x j - bar (aerial x i)) + t • (tangent h j - bar (speed h i)) := by
  rw [cfPoint_move31,cfAerial_move31,cfBar_move31,smul_sub]
  abel

def cfOriginalEdgeFirstJet31 (x v h : Chart K b m) (i : Fin (b+1)) (j : Vertex b m) : K :=
  cfArgFirstJet31 (point x j - aerial x i) (tangent v j - speed v i) (tangent h j - speed h i) -
    cfArgFirstJet31 (point x j - bar (aerial x i))
      (tangent v j - bar (speed v i)) (tangent h j - bar (speed h i))

theorem cfOriginalEdgeFirstJet_closed31 (x v h : Chart K b m) (i : Fin (b+1)) (j : Vertex b m) :
    cfOriginalEdgeFirstJet31 x v h i j - cfOriginalEdgeFirstJet31 x h v i j = 0 := by
  unfold cfOriginalEdgeFirstJet31
  rw [cfArgFirstJet_symm31 (point x j - aerial x i) (tangent v j-speed v i) (tangent h j-speed h i),
    cfArgFirstJet_symm31 (point x j - bar (aerial x i))
      (tangent v j-bar (speed v i)) (tangent h j-bar (speed h i)),sub_self]

#print axioms cfArg_clearedFirstJet31
#print axioms cfOriginalDirectVector_move31
#print axioms cfOriginalReflectedVector_move31
#print axioms cfOriginalEdgeFirstJet_closed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
