import HigherReconstruction.DiagonalBRTVShift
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


namespace Fold
variable {A : Type v} [CommRing A] {p : Periodic A}
    (U : Probe A p)
set_option maxRecDepth 4600

/-- Unfolded degree n has one coefficient for each compatible parity,
with Laurent exponent (n+wᵢ)/2 fixed by the chosen homogeneous basis. -/
abbrev Row (n : ℤ) := {i : U.frame.idx // 2*((n+U.frame.w i)/2) = n+U.frame.w i}

def read (n : ℤ) : U.obj.part n →ₗ[A] (Row U n → A) where
  toFun x i := U.frame.b.repr x.val i.val ((n+U.frame.w i.val)/2)
  map_add' x y := by
    funext i
    simp only [Submodule.coe_add,map_add,Finsupp.add_apply,Pi.add_apply]
    rfl
  map_smul' a x := by
    funext i
    simp only [Submodule.coe_smul_of_tower,RingHom.id_apply,Pi.smul_apply]
    rw [← IsScalarTower.algebraMap_smul (Periodic A) a,map_smul,Finsupp.smul_apply,
      IsScalarTower.algebraMap_smul]
    rfl

theorem weight (n : ℤ) (x : U.obj.part n) (i : U.frame.idx) :
    Mono (n+U.frame.w i) (U.frame.b.repr x.val i) := by
  have h := (le_of_eq (U.frame.grade n)) x.property
  exact h i

theorem injective (n : ℤ) : Function.Injective (read U n) := by
  intro x y h
  apply Subtype.ext
  apply U.frame.b.repr.injective
  ext i : 1
  have hx := weight U n x i
  have hy := weight U n y i
  by_cases hi : 2*((n+U.frame.w i)/2)=n+U.frame.w i
  · exact hx.pack.trans ((congrArg (AddMonoidAlgebra.single ((n+U.frame.w i)/2))
      (congrFun h ⟨i,hi⟩)).trans hy.pack.symm)
  · rw [hx.odd_zero hi,hy.odd_zero hi]

theorem surjective (n : ℤ) : Function.Surjective (read U n) := by
  classical
  intro v
  let c : U.frame.idx → Periodic A := fun i =>
    if hi : 2*((n+U.frame.w i)/2)=n+U.frame.w i then
      AddMonoidAlgebra.single ((n+U.frame.w i)/2) (v ⟨i,hi⟩) else 0
  let x := U.frame.b.equivFun.symm c
  have he (i : U.frame.idx) : U.frame.b.repr x i = c i :=
    congrFun (U.frame.b.equivFun.apply_symm_apply c) i
  have hx : x ∈ U.obj.part n := by
    rw [U.frame.grade]
    intro i
    rw [he]
    unfold c
    split
    · exact Mono.single _ _ (by assumption)
    · exact Mono.zero _
  refine ⟨⟨x,hx⟩,?_⟩
  funext j
  rcases j with ⟨i,hi⟩
  change U.frame.b.repr x i ((n+U.frame.w i)/2) = v ⟨i,hi⟩
  rw [he]
  unfold c
  rw [dif_pos hi, AddMonoidAlgebra.single_apply,if_pos rfl]

def basis (n : ℤ) : Module.Basis (Row U n) A (U.obj.part n) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (read U n) ⟨injective U n,surjective U n⟩)

theorem finite (n : ℤ) : Module.Finite A (U.obj.part n) :=
  Module.Finite.of_basis (basis U n)

#print axioms injective
#print axioms surjective
#print axioms basis
#print axioms finite
end Fold
end HigherReconstruction.PointRecovery.Morita
end
