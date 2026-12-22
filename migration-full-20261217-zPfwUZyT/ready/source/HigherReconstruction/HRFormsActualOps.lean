import HigherReconstruction.HRFormsFinitePair
import HigherReconstruction.HRFormsActualChain
import HigherReconstruction.HRFormsOps

/-! The operations needed to *define* MC simplices with no unspecified
presentation or layerwise theorem, both for the source and target. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] {n m : ℕ}
set_option maxHeartbeats 540000

def polyOps (k : Type) [Field k] (o : Weight.Labels I) (W : ℕ) : Ops k where
  D := vRaw k I W
  δ _ _ := 0
  lowerD := by intros; rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero]
  square := by intros; rfl
  B p q := (polyPair (k:=k) (o:=o) (W:=W) (p:=p) (q:=q)).raw
  lowerB p q := (polyPair (k:=k) (o:=o) (W:=W) (p:=p) (q:=q)).lower

def hochOps [CharZero k] (P : Palette k I) (W : ℕ) : Ops k where
  D := hRaw P W
  δ := (hochChain P W).δ
  lowerD := (hochChain P W).lower
  square := (hochChain P W).square
  B p q := (normalizedPair (P:=P) (W:=W) (p:=p) (q:=q)).raw
  lowerB p q := (normalizedPair (P:=P) (W:=W) (p:=p) (q:=q)).lower

theorem polyPair_eq (o : Weight.Labels I) (W : ℕ) (p q : ℤ) :
    (polyOps k o W).pair p q = polyPair (k:=k) (o:=o) (W:=W) (p:=p) (q:=q) := rfl

theorem normalizedPair_eq [CharZero k] (P : Palette k I) (W : ℕ) (p q : ℤ) :
    (hochOps P W).pair p q = normalizedPair (P:=P) (W:=W) (p:=p) (q:=q) := rfl

theorem unary_eq [CharZero k] (P : Palette k I) (W : ℕ) :
    (hochOps P W).unary = hochChain P W := rfl

#print axioms polyOps
#print axioms hochOps
#print axioms polyPair_eq
#print axioms normalizedPair_eq
#print axioms unary_eq
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
