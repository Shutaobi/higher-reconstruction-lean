import HigherReconstruction.D5GeoCharts
import HigherReconstruction.D5GeoScaling

/-!
# A single signed marking valid after arbitrary coefficient change

A marked vector b is in the preprojective coordinates; the old
surface coordinates are its image by the lifted transition. Both
Cartan space and the three surface coordinates are changed invertibly.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl

variable {K : Type*} [Field K]

open Topology

structure Marking (K : Type*) [Field K] where
  s : K
  p : Equiv.Perm Index
  ε : Vec K
  nz : s ≠ 0
  sq : ∀ i, ε i ^ 2 = 1

namespace Marking
variable (m : Marking K) {A : Type*} [CommRing A] (η : K →+* A)

def over : Vec A ≃ₗ[A] Vec A where
  toFun v i := η (m.s * m.ε (m.p.symm i)) * v (m.p.symm i)
  invFun v i := η ((m.s * m.ε i)⁻¹) * v (m.p i)
  left_inv v := by
    funext i
    dsimp only
    rw [Equiv.symm_apply_apply,← mul_assoc,← map_mul,inv_mul_cancel₀
      (mul_ne_zero m.nz (sign_ne (m.sq i))),map_one,one_mul]
  right_inv v := by
    funext i
    dsimp only
    rw [Equiv.apply_symm_apply,← mul_assoc,← map_mul,mul_inv_cancel₀
      (mul_ne_zero m.nz (sign_ne (m.sq _))),map_one,one_mul]
  map_add' _ _ := by funext i; exact mul_add _ _ _
  map_smul' _ _ := by funext i; exact mul_left_comm _ _ _

theorem over_apply (b : Vec A) (i : Index) :
    m.over η b (m.p i) = η m.s * η (m.ε i) * b i := by
  change η (m.s * m.ε (m.p.symm (m.p i))) * b (m.p.symm (m.p i)) = _
  rw [Equiv.symm_apply_apply,map_mul]

theorem over_ring {D : Type*} [CommRing D] (f : A →+* D) (b : Vec A) (i : Index) :
    f (m.over η b i) = m.over (f.comp η) (f ∘ b) i := by
  obtain ⟨j,rfl⟩ := m.p.surjective i
  simp only [over_apply,map_mul,RingHom.comp_apply,Function.comp_apply]

theorem odd_even : orbitProduct m.ε = 1 ∨ orbitProduct m.ε = -1 :=
  sq_eq_one_iff.mp (product_square _ m.sq)

theorem unit_z : m.s^3 * orbitProduct m.ε ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ m.nz) (sign_ne (product_square _ m.sq))

def scale (a : K) (ha : a ≠ 0) : A ≃ₗ[A] A where
  toFun x := η a * x
  invFun x := η (a⁻¹) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_left_comm _ _ _

def fx := scale η (m.s ^ 4) (pow_ne_zero 4 m.nz)
def fy := scale η (m.s ^ 2) (pow_ne_zero 2 m.nz)
def fz := scale η (m.s ^ 3 * orbitProduct m.ε) m.unit_z

theorem identifies (b : Vec A) (x y z : A) :
    familyH (m.over η b) (m.fx η x) (m.fy η y) (m.fz η z) =
      η (m.s^8) * familyH b x y z := by
  change familyH (m.over η b) (η (m.s^4) * x) (η (m.s^2) * y)
    (η (m.s^3 * orbitProduct m.ε) * z) = _
  rw [map_mul η (m.s^3),map_pow,map_pow,map_pow,map_pow,orbitProduct,map_prod]
  apply scale_H ((isUnit_iff_ne_zero.mpr m.nz).map η) (ε:=η ∘ m.ε) (p:=m.p) _ (m.over_apply η b)
  intro i
  rw [Function.comp_apply,← map_pow,m.sq,map_one]

end Marking

namespace Chart
variable {B U : Type*} {Q : QuotientMap K B} {δ : K → U → U} {singular : U → Prop}
  (moment surface : Chart Q δ singular)

variable [CharZero K] [TopologicalSpace K] [TopologicalSpace B] [T2Space B]
  [(𝓝[≠] (0:K)).NeBot]

theorem compatible {hol : (B ≃ B) → Prop}
    (hc : Continuous Q.proj) (klm : Q.KLM hol) (hh : hol (moment.change surface)) :
    ∃ m : Marking K, ∀ v, Q.proj (m.over (RingHom.id K) v) =
      surface.marking (moment.marking.symm (Q.proj v)) := by
  obtain ⟨L,hL,_,s,p,ε,nz,sq,e⟩ := moment.comparison surface hc klm hh
  let m : Marking K := ⟨s,p,ε,nz,sq⟩
  refine ⟨m,fun v => ?_⟩
  have E : m.over (RingHom.id K) v = L v := by
    funext i
    obtain ⟨j,rfl⟩ := m.p.surjective i
    rw [Marking.over_apply]
    exact (e v j).symm
  rw [E,hL]
  exact rfl

end Chart

end HigherReconstruction.D5Contact.Formal.Geometry.Weyl
