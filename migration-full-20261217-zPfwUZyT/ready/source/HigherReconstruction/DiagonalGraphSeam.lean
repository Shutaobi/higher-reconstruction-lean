import HigherReconstruction.DiagonalGraphTable
import HigherReconstruction.DiagonalGraphJet
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/- Keller, §4.5. Objects on the left belong to A, objects on the
right to B. For F : A → B the only off-diagonal arrows are b ⟶ a
with entries B(b, F a); no inversion or opposite-category ambiguity. -/
namespace Graph
open Sum
variable (F : L.Embedding M)


variable (P : (glue F).Jet)

def push (s : S) : (L.hom s s).X 0 →ₗ[k] (M.hom (F.obj s) (F.obj s)).X 0 :=
  (F.arrow.f s s).app 0

def lval (s : S) : L.ZMap s s 0 := P.z (.inl s)
def rval (t : T) : M.ZMap t t 0 := P.z (.inr t)

/-- At the off-diagonal element 1_(F s), the unary term of the
glued cochain is the homotopy from F z_A(s) to z_B(F s). -/
theorem seam_boundary (s : S) :
    push F s (lval F P s).val - (rval F P (F.obj s)).val ∈
      boundaries (M.hom (F.obj s) (F.obj s)) 0 := by
  have e := P.edge (seam F s)
  change M.m (zero_add 0) (push F s (lval F P s).val) (M.id (F.obj s)) -
    M.m (zero_add 0) (M.id (F.obj s)) (rval F P (F.obj s)).val ∈
      boundaries (M.hom (F.obj s) (F.obj s)) 0 at e
  rw [(M.unit (rval F P (F.obj s)).val).1] at e
  erw [(M.unit (push F s (lval F P s).val)).2] at e
  exact e

theorem seam_class (s : S) :
    F.mapH s s (degreeZero (lval F P s)) = degreeZero (rval F P (F.obj s)) := by
  change degreeZero (L:=M) (U:=F.obj s) (V:=F.obj s)
    (onCycles (F.arrow.f s s) 0 (lval F P s)) = _
  exact (cls_eq _ _).mpr (seam_boundary F P s)

#print axioms seam_boundary
#print axioms seam_class
end Graph
end Table
end HigherReconstruction.PointRecovery.Morita
end
