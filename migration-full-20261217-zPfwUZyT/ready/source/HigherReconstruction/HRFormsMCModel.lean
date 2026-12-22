import HigherReconstruction.HRFormsCurv
import HigherReconstruction.HRFormsActualOps

/-! The simplicial zero locus, defined by the completed curvature rows
themselves. This contains the constraints in all dimensions, not a coskeleton
obtained by repeatedly testing only the 0- and 1-faces. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open DR.Simplicial
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I]

def locus (A : Ops k) : SetData where
  obj n := {x : A.Zero n // A.MC x}
  pull u x := ⟨A.restrict u x.val,A.mc_pull u x.property⟩
  id x := Subtype.ext (A.restrict_id x.val)
  comp u v x := Subtype.ext (A.restrict_comp u v x.val)

def polyMC (k : Type) [Field k] (o : Weight.Labels I) (W : ℕ) : SetData :=
  locus (polyOps k o W)
def hochMC [CharZero k] (P : Palette k I) (W : ℕ) : SetData :=
  locus (hochOps P W)

theorem mc_level (A : Ops k) {n : ℕ} (x : A.Zero n) :
    A.MC x ↔ ∀ f m, (A.curv x f).val m = 0 := by
  constructor
  · intro h f m
    exact congrArg (fun z : A.One n f => z.val m) (h f)
  · intro h f
    exact Subtype.ext (funext (h f))

theorem mc_cuts (A : Ops k) {n : ℕ} (x : A.Zero n) :
    A.MC x ↔ ∀ f m,
      (A.horizontal x f).val m + (A.vertical x f).val m +
        (2:k)⁻¹ • ∑ i : Fin (f+1), (A.term x f i).val m = 0 := by
  rw [mc_level]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro m
  let S := A.D (-(f:ℤ)+1+1)
  change project (U:=Forms k n) S.G S.down m (A.curv x f) = 0 ↔ _
  simp only [Ops.curv,map_add,map_smul,map_sum]
  rfl

#print axioms locus
#print axioms polyMC
#print axioms hochMC
#print axioms mc_cuts
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
