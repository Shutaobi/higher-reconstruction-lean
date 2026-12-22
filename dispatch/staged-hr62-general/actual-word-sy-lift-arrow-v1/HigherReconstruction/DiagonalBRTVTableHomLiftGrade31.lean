import HigherReconstruction.DiagonalBRTVBoundedQuotientTableHomLift31

/-! The literal universe lift of a cochain gives the same cohomology
in every integer degree. This is the graded form of the already
checked H⁰ down/up, without changing any differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.TableHomLift31
open DiagonalTower (Cochain)
open DiagonalClasses (cycles cls exacts H)
open DiagonalEnriched (boundaries boundary_at)
universe u v
variable {k : Type u} [Field k] (D : Cochain.{u,v} k)

def upCycleGrade31 (n : ℤ) : cycles D n →ₗ[k] cycles (liftCochain D) n where
  toFun x := ⟨ULift.up x.val,congrArg ULift.up x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def downCycleGrade31 (n : ℤ) : cycles (liftCochain D) n →ₗ[k] cycles D n where
  toFun x := ⟨x.val.down,congrArg ULift.down x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem upCycleGrade_exact31 (n : ℤ) (x : cycles D n) (hx : x ∈ exacts D n) :
    upCycleGrade31 D n x ∈ exacts (liftCochain D) n := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, n=r+1 := ⟨n-1,by omega⟩
  obtain ⟨z,hz⟩ := (boundary_at (D:=D) (n:=r) x.val).mp hx
  exact (boundary_at (D:=liftCochain D) (n:=r) _).mpr ⟨ULift.up z,congrArg ULift.up hz⟩

private theorem downCycleGrade_exact31 (n : ℤ) (x : cycles (liftCochain D) n)
    (hx : x ∈ exacts (liftCochain D) n) : downCycleGrade31 D n x ∈ exacts D n := by
  obtain ⟨r,rfl⟩ : ∃ r : ℤ, n=r+1 := ⟨n-1,by omega⟩
  obtain ⟨z,hz⟩ := (boundary_at (D:=liftCochain D) (n:=r) x.val).mp hx
  exact (boundary_at (D:=D) (n:=r) _).mpr ⟨z.down,congrArg ULift.down hz⟩

private def upHGrade31 (n : ℤ) : H D n →ₗ[k] H (liftCochain D) n :=
  (exacts D n).mapQ (exacts (liftCochain D) n) (upCycleGrade31 D n) (fun x hx => upCycleGrade_exact31 D n x hx)

private def downHGrade31 (n : ℤ) : H (liftCochain D) n →ₗ[k] H D n :=
  (exacts (liftCochain D) n).mapQ (exacts D n) (downCycleGrade31 D n)
    (fun x hx => downCycleGrade_exact31 D n x hx)

def liftHGradeEquiv31 (n : ℤ) : H D n ≃ₗ[k] H (liftCochain D) n where
  toFun := upHGrade31 D n
  invFun := downHGrade31 D n
  left_inv z := by
    obtain ⟨a,rfl⟩ := (exacts D n).mkQ_surjective z
    rfl
  right_inv z := by
    obtain ⟨a,rfl⟩ := (exacts (liftCochain D) n).mkQ_surjective z
    rfl
  map_add' := map_add (upHGrade31 D n)
  map_smul' := map_smul (upHGrade31 D n)

theorem liftHGradeEquiv31_cls (n : ℤ) (x : cycles D n) :
    liftHGradeEquiv31 D n (cls D n x) = cls (liftCochain D) n (upCycleGrade31 D n x) := rfl

#print axioms liftHGradeEquiv31
#print axioms liftHGradeEquiv31_cls
end HigherReconstruction.PointRecovery.Morita.TableHomLift31
end
