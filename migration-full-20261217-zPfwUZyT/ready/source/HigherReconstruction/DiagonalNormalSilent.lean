import HigherReconstruction.DiagonalNormalHomRestriction
import HigherReconstruction.DiagonalNormalThrough
import HigherReconstruction.DiagonalNormalComplex
import HigherReconstruction.ContactHKRSmallHom
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open HigherReconstruction.DiagonalTower HigherReconstruction.DiagonalClasses
open HigherReconstruction.DiagonalEnriched

namespace Complex

def trivialClass (D : Cochain.{0,0} k) (zero : ∀ n x, D.d n x=0) (d : ℤ) :
    D.X d →ₗ[k] H D d :=
  (cls D d).comp ((LinearMap.id (R:=k) (M:=D.X d)).codRestrict (cycles D d) (zero d))

theorem trivialBijective (D : Cochain.{0,0} k) (zero : ∀ n x, D.d n x=0) (d : ℤ) :
    Function.Bijective (trivialClass D zero d) := by
  constructor
  · intro x y h
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, d=m+1 := ⟨d-1,by omega⟩
    have t : x-y ∈ boundaries D (m+1) :=
      (cls_eq (D:=D) (n:=m+1) ⟨x,zero _ x⟩ ⟨y,zero _ y⟩).mp h
    obtain ⟨z,hz⟩ := (boundary_at _).mp t
    exact sub_eq_zero.mp (hz.symm.trans (zero m z))
  · intro x
    obtain ⟨z,rfl⟩ := (exacts D d).mkQ_surjective x
    exact ⟨z.val,rfl⟩

def trivialH (D : Cochain.{0,0} k) (zero : ∀ n x, D.d n x=0) (d : ℤ) :
    H D d ≃ₗ[k] D.X d :=
  (LinearEquiv.ofBijective _ (trivialBijective D zero d)).symm

theorem trivialH_cls (D : Cochain.{0,0} k) (zero : ∀ n x, D.d n x=0)
    (x : cycles D d) : trivialH D zero d (cls D d x) = x.val :=
  (LinearEquiv.ofBijective _ (trivialBijective D zero d)).symm_apply_apply x.val

#print axioms trivialBijective
#print axioms trivialH_cls
end Complex

open Small
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

theorem derivative_vanish {f : ModuleAt k I n →ₗ[k] Exterior k I}
    (hf : EMap (little (evenBar k I) I n) (regular (evenBar k I)) d f)
    (z : ModuleAt k I (n+1)) : f (derivative k I n z) = 0 := by
  refine (little (evenBar k I) I (n+1)).all (fun x => f (derivative k I n x) = 0) z ?_ ?_ ?_
  · intro p x hx
    exact graded_hom_zero (Palette.choose k I) d f (small_actions hf) (small_degree hf) (p:=p) hx
  · simp
  · intro x y hx hy;rw [map_add,map_add,hx,hy,add_zero]

theorem silent (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] :
    ∀ n x, ((dividedComplex k I).total (regular (evenBar k I))).d n x = 0 := by
  intro d x
  apply Complex.ext
  intro n z
  cases n with
  | zero => rfl
  | succ n =>
    let g : (dividedComplex k I).Co (regular (evenBar k I)) d := x
    change parity k (d+1) • (g n).val (derivative k I n z) = (0:Exterior k I)
    exact (congrArg (fun y : Exterior k I => parity k (d+1) • y)
      (derivative_vanish (d:=d) (n:=n) (f:=(g n).val) (Complex.atLength g n) z)).trans (smul_zero _)

#print axioms derivative_vanish
#print axioms silent
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
