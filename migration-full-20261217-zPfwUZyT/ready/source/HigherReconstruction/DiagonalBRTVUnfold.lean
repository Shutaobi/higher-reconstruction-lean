import HigherReconstruction.DiagonalBRTVRows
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

theorem periodic (i q : ℤ) (a : A) (x : U.obj.part i) :
    (AddMonoidAlgebra.single q a : Periodic A) • x.val ∈ U.obj.part (2*q+i) := by
  rw [U.frame.grade]
  intro j
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,add_assoc]
  exact (Mono.single a q rfl).mul (weight U i x j)

def d₁ : U.obj.part (-1) →ₗ[A] U.obj.part 0 :=
  ((U.obj.D.restrictScalars A).domRestrict (U.obj.part (-1))).codRestrict _ (by
    intro x
    exact U.obj.homogeneous (-1) x.val x.property)

def d₀ : U.obj.part 0 →ₗ[A] U.obj.part (-1) :=
  (((AddMonoidAlgebra.single (-1) (1 : A) : Periodic A) • U.obj.D).restrictScalars A
    |>.domRestrict (U.obj.part 0)).codRestrict _ (by
      intro x
      let y : U.obj.part 1 := ⟨_,U.obj.homogeneous 0 x.val x.property⟩
      exact periodic U 1 (-1) 1 y)

variable {f : A} (V : Probe A (AddMonoidAlgebra.single 1 f))

theorem square (x : V.obj.part 0) : d₁ V (d₀ V x) = f • x := by
  apply Subtype.ext
  change V.obj.D ((AddMonoidAlgebra.single (-1) (1 : A) : Periodic A) • V.obj.D x.val) = f • x.val
  rw [map_smul,V.obj.square,smul_smul,AddMonoidAlgebra.single_mul_single,one_mul,
    ← IsScalarTower.algebraMap_smul (Periodic A) f x.val]
  rfl

theorem square' (x : V.obj.part (-1)) : d₀ V (d₁ V x) = f • x := by
  apply Subtype.ext
  change (AddMonoidAlgebra.single (-1) (1 : A) : Periodic A) • V.obj.D (V.obj.D x.val) = f • x.val
  rw [V.obj.square,smul_smul,AddMonoidAlgebra.single_mul_single,one_mul,
    ← IsScalarTower.algebraMap_smul (Periodic A) f x.val]
  rfl

abbrev cok := V.obj.part 0 ⧸ LinearMap.range (d₁ V)

theorem cok_finite : Module.Finite A (cok V) := by
  letI := finite V 0
  exact Module.Finite.of_surjective (LinearMap.range (d₁ V)).mkQ (Submodule.mkQ_surjective _)

theorem killed (x : cok V) : f • x = 0 := by
  obtain ⟨x,rfl⟩ := (LinearMap.range (d₁ V)).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,square V x⟩

#print axioms square
#print axioms square'
#print axioms cok_finite
#print axioms killed
end Fold
end HigherReconstruction.PointRecovery.Morita
end
