import HigherReconstruction.ExteriorCoordinates
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-! The actual exterior diagonal algebra, before adjoining the Laurent
factor. Working in Exterior(V ⊕ V) retains the crossed Koszul signs of
the two sets of odd axes (not an ordinary commuting tensor product). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.ExteriorDiagonal

open HigherReconstruction.ExteriorCoordinates
universe u
variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

abbrev E := ExteriorAlgebra k V
abbrev EE := ExteriorAlgebra k (V × V)

def total : V × V →ₗ[k] V := LinearMap.fst _ _ _ + LinearMap.snd _ _ _

def other : V →ₗ[k] V × V := (0 : V →ₗ[k] V).prod LinearMap.id

def lambda : V →ₗ[k] V × V := (LinearMap.id : V →ₗ[k] V).prod (-LinearMap.id)

def shear : (V × V) ≃ₗ[k] (V × V) where
  toFun x := (x.1,x.2-x.1)
  invFun x := (x.1,x.1+x.2)
  map_add' x y := by simp [sub_add_sub_comm]
  map_smul' c x := by simp [smul_sub]
  left_inv x := by simp [add_sub_cancel]
  right_inv x := by simp

@[simp] theorem total_apply (v : V × V) : total (k:=k) v = v.1+v.2 := rfl
@[simp] theorem other_apply (v : V) : other (k:=k) v = (0,v) := rfl
@[simp] theorem lambda_apply (v : V) : lambda (k:=k) v = (v,-v) := rfl

def diag : EE (k:=k) (V:=V) →ₐ[k] E (k:=k) (V:=V) := ExteriorAlgebra.map total

def sec : E (k:=k) (V:=V) →ₐ[k] EE (k:=k) (V:=V) := ExteriorAlgebra.map other

def lam (v : V) : EE (k:=k) (V:=V) := ExteriorAlgebra.ι k (lambda (k:=k) v)

def diagonalIdeal : TwoSidedIdeal (EE (k:=k) (V:=V)) :=
  TwoSidedIdeal.span (Set.range (lam (k:=k) (V:=V)))

@[simp] theorem diag_ι (v : V × V) :
    diag (k:=k) (ExteriorAlgebra.ι k v) = ExteriorAlgebra.ι k (v.1+v.2) := by
  simp [diag]

@[simp] theorem sec_ι (v : V) :
    sec (k:=k) (ExteriorAlgebra.ι k v) = ExteriorAlgebra.ι k ((0:V),v) := by
  simp [sec]

@[simp] theorem sec_split (x : E (k:=k) (V:=V)) :
    diag (k:=k) (sec (k:=k) x) = x := by
  have he : (diag (k:=k) (V:=V)).comp (sec (k:=k) (V:=V)) = AlgHom.id k _ := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp
  exact AlgHom.congr_fun he x

@[simp] theorem diag_lambda (x : V) : diag (k:=k) (lam (k:=k) x) = 0 := by
  simp [lam]

theorem shear_on_lambda (x : V) :
    exteriorCongr (shear (k:=k) (V:=V)) (ExteriorAlgebra.ι k (x,0)) = lam (k:=k) x := by
  rw [exteriorCongr_creation]
  change ExteriorAlgebra.ι k (x,0-x) = ExteriorAlgebra.ι k (x,-x)
  simp

theorem difference (x : EE (k:=k) (V:=V)) :
    x - sec (k:=k) (diag (k:=k) x) ∈ diagonalIdeal (k:=k) (V:=V) := by
  let Q := diagonalIdeal (k:=k) (V:=V)
  let p := (sec (k:=k) (V:=V)).comp (diag (k:=k) (V:=V))
  change x-p x ∈ Q
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [p.commutes,sub_self]; exact Q.zero_mem
  | add x y hx hy =>
    rw [map_add,← sub_add_sub_comm]
    exact Q.add_mem hx hy
  | ι_mul x v hx =>
    let a : EE (k:=k) (V:=V) := ExteriorAlgebra.ι k v
    have ha : a-p a ∈ Q := by
      have he : a-p a = lam (k:=k) v.1 := by
        change ExteriorAlgebra.ι k v - sec (k:=k) (diag (k:=k) (ExteriorAlgebra.ι k v)) = _
        rw [diag_ι,sec_ι,← map_sub]
        congr 1
        rcases v with ⟨y,z⟩
        change (y-0,z-(y+z)) = (y,-y)
        simp
      rw [he]
      exact TwoSidedIdeal.subset_span ⟨v.1,rfl⟩
    change a*x-p (a*x) ∈ Q
    rw [map_mul,show a*x-p a*p x = (a-p a)*x+p a*(x-p x) by noncomm_ring]
    exact Q.add_mem (Q.mul_mem_right _ _ ha) (Q.mul_mem_left _ _ hx)

theorem kernel_exact :
    TwoSidedIdeal.ker (diag (k:=k) (V:=V)) = diagonalIdeal (k:=k) (V:=V) := by
  apply le_antisymm
  · intro x h
    have e := (TwoSidedIdeal.mem_ker _).mp h
    simpa [e] using difference (k:=k) x
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact (TwoSidedIdeal.mem_ker _).mpr (diag_lambda (k:=k) x)

#print axioms shear_on_lambda
#print axioms sec_split
#print axioms kernel_exact
end HigherReconstruction.ContactFormal.ExteriorDiagonal
