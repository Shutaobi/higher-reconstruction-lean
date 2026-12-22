import HigherReconstruction.D5GeoMarked
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Both original arcs restrict at t=0 to the same map from the Cartan
space, and that common point gives a natural identification on terms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine
open GenericDoubleRoot Singular Weyl
open scoped TensorProduct
universe u
variable {K : Type u} [Field K]

theorem residue_coordinate (c : K) (i : Fin 5) :
    PowerSeries.constantCoeff (diskArc c i) = 0 := by
  have h := congrFun (Weyl.map_arc (PowerSeries.constantCoeff : Base K →+* K)
    PowerSeries.C PowerSeries.X c) i
  change PowerSeries.constantCoeff (diskArc c i) =
    cartanArc ((PowerSeries.constantCoeff : Base K →+* K).comp PowerSeries.C)
      (PowerSeries.constantCoeff PowerSeries.X) c i at h
  rw [h,PowerSeries.constantCoeff_X]
  fin_cases i <;> simp [cartanArc,b1,b2,b3,b4,b5,rootCore]

/-- The equality is on the original marked coordinates, not after
permuting either set of vertices. -/
theorem residue_parameter (c : K) :
    (PowerSeries.constantCoeff : Base K →+* K).comp (parameter c) =
      MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [parameter_C]
  · intro i
    simp [parameter_X,residue_coordinate]

def pointScalar : Algebra (Cartan K) K :=
  (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5 → K)).toAlgebra

def residueScalar : Algebra (Base K) K :=
  (PowerSeries.constantCoeff : Base K →+* K).toAlgebra

attribute [local instance] pointScalar residueScalar

variable [Algebra (Cartan K) (Base K)]

theorem point_tower (c : K) (mark : algebraMap (Cartan K) (Base K) = parameter c) :
    IsScalarTower (Cartan K) (Base K) K := by
  apply IsScalarTower.of_algebraMap_eq
  intro a
  rw [mark]
  exact (congrArg (fun f : Cartan K →+* K => f a) (residue_parameter c)).symm

section Terms
variable {B O S : Type u} [CommRing B] [CommRing O] [CommRing S]
  [Algebra B O] [Algebra B S] [Algebra O S] [IsScalarTower B O S]
  {N P : Type u} [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P]

def centralTerm (N : Type u) [AddCommGroup N] [Module B N] :
    S ⊗[O] (O ⊗[B] N) ≃ₗ[S] S ⊗[B] N :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange B O S S N

theorem read_original (x : N) :
    centralTerm N ((1 : S) ⊗ₜ[O] ((1 : O) ⊗ₜ[B] x)) = (1 : S) ⊗ₜ[B] x := by
  rw [centralTerm,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]

theorem read_restriction (f : N →ₗ[B] P) (x : S ⊗[O] (O ⊗[B] N)) :
    f.baseChange S (centralTerm N x) =
      centralTerm P (((f.baseChange O).baseChange S) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul t y => rfl
end Terms

#print axioms residue_coordinate
#print axioms residue_parameter
#print axioms point_tower
#print axioms centralTerm
#print axioms read_original
#print axioms read_restriction
end HigherReconstruction.D5Contact.Formal.Geometry.Affine
