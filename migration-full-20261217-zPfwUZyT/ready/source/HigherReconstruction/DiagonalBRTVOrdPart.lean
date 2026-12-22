import HigherReconstruction.DiagonalBRTVFormalProj
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

namespace Shape

/-- Parity vectors in the ordinary matrix model. -/
def part (s : Shape) (A : Type v) [CommRing A] (i : ℤ) : Submodule A (s.idx → A) where
  carrier := {v | ∀ j, 2*((i+s.w j)/2) ≠ i+s.w j → v j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {x y} hx hy j h := by rw [Pi.add_apply,hx j h,hy j h,zero_add]
  smul_mem' c x hx j h := by rw [Pi.smul_apply,hx j h,smul_zero]

end Shape

variable (U : Probe A p)
def select (n : ℤ) : U.obj.part n →ₗ[A] (shape U).part A n :=
  ((coord U).domRestrict (U.obj.part n)).codRestrict _ (by
    intro x j h
    change evalOne A (U.frame.b.repr x.val j) = 0
    rw [(Fold.weight U n x j).odd_zero h,map_zero])

theorem select_bij (n : ℤ) : Function.Bijective (select U n) := by
  constructor
  · intro x y h
    exact coord_injective U n (congrArg Subtype.val h)
  · intro w
    obtain ⟨x,h⟩ := Fold.surjective U n (fun j => w.val j.val)
    refine ⟨x,Subtype.ext ?_⟩
    funext j
    by_cases e : 2*((n+U.frame.w j)/2) = n+U.frame.w j
    · exact (coord_basis x ⟨j,e⟩).trans (congrFun h ⟨j,e⟩)
    · exact ((select U n x).property j e).trans (w.property j e).symm

def selectIso (n : ℤ) : U.obj.part n ≃ₗ[A] (shape U).part A n :=
  LinearEquiv.ofBijective (select U n) (select_bij U n)

#print axioms select_bij
#print axioms selectIso
end Z2
end HigherReconstruction.PointRecovery.Morita
end
