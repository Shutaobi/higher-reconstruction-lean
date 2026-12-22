import HigherReconstruction.D5GeoCompletedChartProduct
import HigherReconstruction.D5GeoCechSquare

/-! Regroup the finite product into the actual original intersections.
The signed differential, all composites and the local products refer
to the very same restrictions on the original ordered cover. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open Cech TensorProduct
universe u
variable {U : Type u} [CommRing U] (Z : Type u) [CommRing Z] [Algebra U Z]
    {m : ℕ} {E : Finset (Fin m) → Type u}
section
variable [∀ s, AddCommGroup (E s)] [∀ s, Module U (E s)]
    (ρ : StrictRestrictions (B:=U) (E:=E))

def scalarFaces : StrictRestrictions (B:=Z) (E:=fun s => Z ⊗[U] E s) where
  restrict h := (ρ.restrict h).baseChange Z
  trans h j x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a e => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul,ρ.trans h j]

#print axioms scalarFaces

def present (n : ℕ) : Z ⊗[U] Slots E n ≃ₗ[Z] Slots (fun s => Z ⊗[U] E s) n :=
  TensorProduct.piRight U Z Z (fun s : Intersection m n => E s.val)

theorem present_tmul (n : ℕ) (z : Z) (x : Slots E n) (s : Intersection m n) :
    present Z n (z ⊗ₜ[U] x) s = z ⊗ₜ[U] x s := rfl

theorem present_delta (n : ℕ) (x : Z ⊗[U] Slots E n) :
    present Z (n+1) ((Cech.delta ρ.edges n).baseChange Z x) =
      Cech.delta (scalarFaces Z ρ).edges n (present Z n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    funext s
    rw [LinearMap.baseChange_tmul,present_tmul,delta_apply,delta_apply,TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hz := map_zsmul (TensorProduct.mk U Z (E s.val) z)
      (Cech.sign s.val i.val) (ρ.edges s.val i (x (face s i)))
    exact hz
#print axioms present_delta

end

section
variable [∀ s, Ring (E s)] [∀ s, Algebra U (E s)]
    {Γ : Type u} [Ring Γ] [Algebra U Γ]

def chartInsert (n : ℕ) : Slots E n →+* Slots (fun s => Z ⊗[U] E s) n where
  toFun x s := (1:Z) ⊗ₜ[U] x s
  map_one' := by funext s; rfl
  map_zero' := by funext s; exact TensorProduct.tmul_zero _ _
  map_add' x y := by funext s; exact TensorProduct.tmul_add _ _ _
  map_mul' x y := by
    funext s
    change (1:Z) ⊗ₜ[U] (x s * y s) = ((1:Z) ⊗ₜ[U] x s) * ((1:Z) ⊗ₜ[U] y s)
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]

def presentAlg (n : ℕ) : Z ⊗[U] Slots E n ≃ₐ[Z] Slots (fun s => Z ⊗[U] E s) n :=
  (originalAlgebra (U:=U) (Z:=Z) (Γ:=Slots E n) (A:=Slots (fun s => Z ⊗[U] E s) n)
    (present (U:=U) (E:=E) Z n).symm (chartInsert (U:=U) (E:=E) Z n)
    (fun x => (present (U:=U) (E:=E) Z n).symm_apply_apply ((1:Z) ⊗ₜ[U] x))).symm

theorem present_mark (read : ∀ t : Intersection m 0, Γ →ₐ[U] E t.val) (p : Γ)
    (s : Intersection m 0) :
    presentAlg (U:=U) (E:=E) Z 0 ((1:Z) ⊗ₜ[U] (augmentationAlg E read p)) s = (1:Z) ⊗ₜ[U] read s p := rfl
end

#print axioms presentAlg
#print axioms present_mark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
