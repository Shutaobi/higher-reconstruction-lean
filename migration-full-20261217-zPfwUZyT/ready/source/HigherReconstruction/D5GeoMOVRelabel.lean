import HigherReconstruction.D5GeoMOVHilbert

/-!
The bivalent label is intrinsic even under unmarked specialization:
equivalences preserve the diagonal ranks, and 4 occurs only once.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace MOV
universe u
variable {K P : Type u} [Field K] [Ring P] [Algebra K P] {b : Weyl.Vec K} (D : Diagram b P)

def inner (K : Type u) [Field K] [Algebra K P] (u : Pˣ) : P ≃ₐ[K] P where
  toFun x := u.val*x*(u⁻¹:Pˣ).val
  invFun x := (u⁻¹:Pˣ).val*x*u.val
  left_inv x := by dsimp only; rw [← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]
  right_inv x := by dsimp only; rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one]
  map_mul' x y := by
    rw [← mul_assoc _ _ (u⁻¹:Pˣ).val,← mul_assoc _ u.val,mul_assoc _ (u⁻¹:Pˣ).val,
      Units.inv_mul,mul_one]
    simp only [mul_assoc]
  map_add' x y := by rw [mul_add,add_mul]
  commutes' a := by rw [← Algebra.commutes,mul_assoc,Units.mul_inv,mul_one]

theorem preserve (α : P ≃ₐ[K] P) {i j : V} (e : α (D.E i) = D.E j) {x : P}
    (hx : x ∈ block D i i) : α x ∈ block D j j := by
  rw [block_iff] at *
  rw [← e,← map_mul,← map_mul,hx.1,hx.2]
  exact ⟨rfl,rfl⟩

def change (α : P ≃ₐ[K] P) {i j : V} (e : α (D.E i) = D.E j) :
    block D i i ≃ₗ[K] block D j j where
  toFun x := ⟨α x.val,preserve D α e x.property⟩
  invFun x := ⟨α.symm x.val,preserve D α.symm (by rw [← e,α.symm_apply_apply]) x.property⟩
  left_inv x := Subtype.ext (α.symm_apply_apply _)
  right_inv x := Subtype.ext (α.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add α x.val y.val)
  map_smul' r x := Subtype.ext (map_smul α r x.val)

theorem fixed (eq : Equation (dim D)) (α : P ≃ₐ[K] P) (j : V)
    (e : α (D.E 1) = D.E j) : j=1 :=
  bivalent _ eq j (change D α e).finrank_eq.symm

theorem fixed_up_to (eq : Equation (dim D)) (α : P ≃ₐ[K] P) (u : Pˣ) (j : V)
    (e : α (D.E 1) = u.val*D.E j*(u⁻¹:Pˣ).val) :
    α (D.E 1) = u.val*D.E 1*(u⁻¹:Pˣ).val := by
  have he : α (D.E 1) = inner K u (D.E j) := e
  have hj := fixed D eq (α.trans (inner K u).symm) j (by
    rw [AlgEquiv.trans_apply,he,AlgEquiv.symm_apply_apply])
  rwa [hj] at e

end MOV
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
