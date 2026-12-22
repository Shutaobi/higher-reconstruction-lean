import HigherReconstruction.MHFull

/-!
# Re-express actual nonpositive COS objects and arrows as ordinary dg algebras
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
universe u
variable {k : Type u} [Field k] {S T U : DG k}

def regrade (X : COS.AlgebraDG k) (h : X.Nonpositive) : DG k where
  T := X.T
  gr := ⟨X.W,X.d,X.valid.square,X.valid.shift⟩
  direct := X.valid.grading
  one_mem := X.valid.unit
  weight := X.valid.product
  negative := by
    intro i x hi hx
    change x ∈ X.W i at hx
    rw [h i hi] at hx
    exact hx
  deriv := by
    intro i x hx y
    change x ∈ X.W i at hx
    rcases le_or_gt i 0 with hi|hi
    · have he := X.valid.leibniz hx y
      rw [Windows.sign_nat,← show (-i).toNat = i.natAbs from by omega] at he
      exact he
    · rw [h i hi] at hx
      rw [show x = 0 from hx,zero_mul,map_zero,zero_mul,zero_mul,smul_zero,add_zero]

def reverseMap (f : COS.Edge (obj S) (obj T)) : DG.Map S T :=
  ⟨f.f.alg,fun h => f.f.grade h,f.f.chain⟩

theorem reverse_comm (f : COS.Edge (obj S) (obj T)) (i : ℤ) (x : (whole S.gr).H i) :
    f.equiv i (coho S i x) = coho T i ((wholeMap (reverseMap f).chain).onH i x) :=
  onH (reverseMap f) i x

def reverseEdge (f : COS.Edge (obj S) (obj T)) : DG.Arrow S T where
  toMap := reverseMap f
  quasi := by
    intro i
    constructor
    · intro a b e
      apply (coho S i).injective
      apply (f.equiv i).injective
      rw [reverse_comm,reverse_comm,e]
    · intro y
      obtain ⟨a,ha⟩ := (f.equiv i).surjective (coho T i y)
      obtain ⟨x,rfl⟩ := (coho S i).surjective a
      exact ⟨x,(coho T i).injective ((reverse_comm f i x).symm.trans ha)⟩

def upper (X : COS.AlgebraDG k) : DG k := regrade X.tau X.tau_nonpositive

theorem nonpos (S : DG k) : (obj S).Nonpositive := by
  intro i hi
  exact bot_unique (fun _ hx => S.negative hi hx)

def into (S : DG k) : COS.Edge (obj (upper (obj S))) (obj S) :=
  ⟨(obj S).incl,(obj S).incl_quasi_iff.mpr ((obj S).connective_of_nonpositive (nonpos S))⟩

def step {X Y : COS.AlgebraDG k} (f : COS.Edge X Y) : DG.Arrow (upper X) (upper Y) :=
  reverseEdge (S:=upper X) (T:=upper Y) f.tau

#print axioms regrade
#print axioms reverseEdge
#print axioms into
#print axioms step
end HigherReconstruction.PCDual.Handoff
