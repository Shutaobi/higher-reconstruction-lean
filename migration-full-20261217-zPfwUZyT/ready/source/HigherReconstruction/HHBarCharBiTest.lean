import HigherReconstruction.HHBarCharBiEval
import HigherReconstruction.HHBarCharBiQuasi

/-! Closed homogeneous maps on the underlying two-sided bar. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalRight DiagonalDGA DiagonalOrdinary
open scoped TensorProduct
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {p q n : ℤ}
  {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k}
set_option maxHeartbeats 640000


structure Test (D : RawDG k g) (n : ℤ) where
  raw : Co k A
  grade : ∀ {q} {v : V k A}, v ∈ piece k g q → Grade g (n+q-1) (raw v)
  compat : Compatible D n raw
  closed : ∀ {v}, v ∈ AtLeast k A 2 →
    D.d (raw v) = koszulSign k n • raw (bd D v)

def baseTest (D : RawDG k g) : Test D 0 where
  raw := aug D
  grade hv := by rw [zero_add];exact aug_grade D hv
  compat := aug_compatible D
  closed _ := by rw [sign_zero,one_smul,aug_d]

def markedTest (z : D.bar.cycles p) : Test D (p+1) where
  raw := coeval z
  grade := coeval_grade z
  compat := eval_compatible D (p+1) (symbol z)
  closed := coeval_closed z

#print axioms baseTest
#print axioms markedTest
end HigherReconstruction.Characteristic.DiagonalBar
