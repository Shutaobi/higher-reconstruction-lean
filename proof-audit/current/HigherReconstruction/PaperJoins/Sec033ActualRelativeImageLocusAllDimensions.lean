import HigherReconstruction.PaperJoins.Sec033ActualRelativeTensorSignedRange
import HigherReconstruction.PaperJoins.Sec033ActualRestrictedNativeWindowOps

/-! Literal range form of the all-dimensional relative MC locus. The
carrier is the actual ambient polynomial-form MC equation, with every
finite coefficient constrained to the tensor image of the actual
relative window. Faces and degeneracies preserve this image. -/
noncomputable section
namespace HigherReconstruction.HRForms.RelativeWindowOps33
open scoped TensorProduct Classical
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.DR.Simplicial
variable {k : Type} [Field k] {A : Ops k} (S : RelativeWindowOps33 A)
set_option maxHeartbeats 1000000

def zeroRange {n : ℕ} (x : A.Zero n) : Prop :=
  ∀ (a m : ℕ), (x a).val m∈relativeTensorRange33 (U:=↥(piece k n a)) (S.space (-(a:ℤ)+1) m)

theorem zeroRange_pull33 {n l : ℕ} (θ : Fin (l+1) → Fin (n+1)) {x : A.Zero n}
    (hx : S.zeroRange x) : S.zeroRange (A.restrict θ x) := by
  intro a m
  obtain ⟨y,hy⟩ := hx a m
  let R := S.space (-(a:ℤ)+1) m
  refine ⟨(pullPiece k θ a).lTensor R y,?_⟩
  change R.subtype.rTensor ↥(piece k l a) ((pullPiece k θ a).lTensor R y) =
    (pullPiece k θ a).lTensor ((A.D (-(a:ℤ)+1)).G m) ((x a).val m)
  rw [←hy]
  clear hx hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u v => rfl

def imageLocus33 : SetData where
  obj n := {x : (locus A).obj n // S.zeroRange x.val}
  pull θ x := ⟨(locus A).pull θ x.val,S.zeroRange_pull33 θ x.property⟩
  id x := Subtype.ext ((locus A).id x.val)
  comp θ φ x := Subtype.ext ((locus A).comp θ φ x.val)

#print axioms zeroRange_pull33
#print axioms imageLocus33
end HigherReconstruction.HRForms.RelativeWindowOps33
