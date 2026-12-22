import HigherReconstruction.PeifferPresentation
import HigherReconstruction.HHPeriodFree

/-! # Right multiplication by a period class

We use right multiplication so no commutativity of the period with H⁰ is
needed in the subsequent left module comparison. All assertions are on
the actual cohomology quotients. The comparison with the unit is up to
a boundary, with the Koszul sign on its explicit primitive.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open HHPrimitive COS HHBarMap
universe u

open HHBarMap.DGSide BarCoderivation BarDesuspension Periodic
variable {k : Type u} [Field k] {L : AlgebraDG k} {s t i j : ℤ}


def times (x : Cy L s) (e : i+s=j) : Cy L i →ₗ[k] Cy L j where
  toFun a := product a x e
  map_add' a b := Subtype.ext (add_mul a.val b.val x.val)
  map_smul' c a := Subtype.ext (smul_mul_assoc c a.val x.val)

def right (x : Cy L s) (e : i+s=j) : H L i →ₗ[k] H L j :=
  (At.boundaries L.W L.d i).mapQ _ (times x e) (by
    rintro a ⟨v,hv,h⟩
    have zero : L.d x.val = 0 := x.property.2
    refine ⟨v*x.val,?_,?_⟩
    · rw [show j-1=i-1+s by omega]
      exact L.valid.product hv x.property.1
    · change L.d (v*x.val) = a.val*x.val
      change L.d v = a.val at h
      rw [L.valid.leibniz hv,h,zero,mul_zero,smul_zero,add_zero])

theorem right_mk (x : Cy L s) (e : i+s=j) (a : Cy L i) :
    right x e (cls L i a) = cls L j (product a x e) := rfl

theorem inverse_term (x : Cy L s) (y : Cy L t) (e : i+s=j) (f : j+t=i)
    (h : ∃ z ∈ L.W (-1), L.d z = x.val*y.val - 1) (a : H L i) :
    right y f (right x e a) = a := by
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨v,rfl⟩ := (At.boundaries L.W L.d i).mkQ_surjective a
  change right y f (right x e (cls L i v)) = cls L i v
  rw [right_mk,right_mk,← sub_eq_zero,← map_sub]
  apply (At.zero_iff _).mpr
  have z : L.d v.val = 0 := v.property.2
  refine ⟨koszulSign k i • (v.val*w),(L.W _).smul_mem _ ?_,?_⟩
  · rw [show i-1=i+(-1) by omega]
    exact L.valid.product v.property.1 hw
  · change _ = v.val*x.val*y.val - v.val
    rw [map_smul,L.valid.leibniz v.property.1,z,zero_mul,zero_add,sign_smul_involutive,
      h,mul_sub,mul_one,mul_assoc]

def step (u : PeriodUnit L (-2)) (e : i+(-2)=j) : H L i ≃ₗ[k] H L j :=
  LinearEquiv.ofLinear (right u.x e) (right u.y (show j+ -(-2)=i by omega))
    (LinearMap.ext (fun a => inverse_term u.y u.x _ _ u.yx a))
    (LinearMap.ext (fun a => inverse_term u.x u.y _ _ u.xy a))

theorem step_mk (u : PeriodUnit L (-2)) (e : i+(-2)=j) (a : Cy L i) :
    step u e (cls L i a) = cls L j (product a u.x e) := rfl

theorem prod_congr (z : Cy L 0) {a b : Cy L i} (h : cls L i a = cls L i b) :
    cls L i (product z a (zero_add i)) = cls L i (product z b (zero_add i)) := by
  rw [← sub_eq_zero,← map_sub] at h ⊢
  obtain ⟨w,hw,dw⟩ := (At.zero_iff _).mp h
  have dz : L.d z.val = 0 := z.property.2
  apply (At.zero_iff _).mpr
  refine ⟨z.val*w,?_,?_⟩
  · have m := L.valid.product z.property.1 hw
    rwa [zero_add] at m
  · change L.d (z.val*w) = z.val*a.val - z.val*b.val
    rw [L.valid.leibniz z.property.1,dz,zero_mul,zero_add,sign_zero,one_smul,dw,
      Submodule.coe_sub,mul_sub]

#print axioms step
#print axioms prod_congr
end HigherReconstruction.PeifferBar.NCCR

