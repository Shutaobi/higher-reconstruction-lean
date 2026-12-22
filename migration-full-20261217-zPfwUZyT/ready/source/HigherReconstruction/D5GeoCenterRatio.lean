import HigherReconstruction.D5GeoOddUnits

/-!
The central defect of odd multiplication. The calculation
ψ(b)ψ(c) = ψ(bc)·D whenever ce=c, D=ψ(ω⁻¹)ψ(ω),
avoids extending any inverse beyond its corner. In particular b need
not lie in the corner. Neither division by t nor generic injectivity
on the whole even algebra occurs in this argument.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}


structure CentralUnit {A : Type u} [Ring A] (e d : A) : Prop where
  corner : Supported e d
  inv : ∃ z, Supported e z ∧ d*z=e ∧ z*d=e
  central : ∀ x : A, Supported e x → d*x=x*d

namespace EvenChange
variable (p : EvenChange X Y φ) {e : R} {w : W} (h : OddUnit X e w)

def defect : W' := p.ψ h.v * p.ψ w

theorem left_pair {b c : W} (hb : b ∈ X.B) (hc : c ∈ X.B) (a : W) :
    p.ψ (b*c*a) = p.ψ (b*c) * p.ψ a := by
  obtain ⟨r,hr⟩ := X.pair hb hc
  rw [← hr,p.left,p.marked]

theorem right_pair {b c : W} (hb : b ∈ X.B) (hc : c ∈ X.B) (a : W) :
    p.ψ (a*(b*c)) = p.ψ a * p.ψ (b*c) := by
  obtain ⟨r,hr⟩ := X.pair hb hc
  rw [← hr,p.right,p.marked]

theorem product_defect {b c : W} (hb : b ∈ X.B) (hc : c ∈ X.B) (he : c*X.i e = c) :
    p.ψ b * p.ψ c = p.ψ (b*c) * p.defect h := by
  unfold defect
  rw [← mul_assoc,← p.left_pair hb hc, mul_assoc b, p.right_pair hc h.inverse,
    mul_assoc, ← p.left_pair hc h.inverse, mul_assoc c,h.vw,he]

theorem defect_ratio :
    p.ψ (w*w) * p.defect h = p.ψ w * p.ψ w :=
  (p.product_defect h h.odd h.odd h.corner.2).symm

theorem defect_commutes (a : S) (ha : Supported (φ e) a) :
    p.defect h * Y.i a = Y.i a * p.defect h := by
  obtain ⟨r,rfl⟩ := φ.surjective a
  have hr : Supported e r := by
    unfold Supported at *
    rw [← map_mul,← map_mul,φ.injective.eq_iff,φ.injective.eq_iff] at ha
    exact ha
  have sup := h.corner.mul (X.support.mpr hr)
  unfold defect
  rw [mul_assoc,← p.right,p.product_defect h h.inverse (X.right h.odd r) sup.2,
    ← mul_assoc,h.vw,← map_mul,hr.1,p.marked]
  rfl

theorem defect_unit {f : W'} (k : OddUnit Y (φ e) f) :
    ∃ d, CentralUnit (φ e) d ∧ Y.i d = p.defect h := by
  obtain ⟨m⟩ := p.preserve_unit h k
  obtain ⟨n⟩ := p.preserve_unit h.symm k
  obtain ⟨d,hd⟩ := Y.pair n.odd m.odd
  obtain ⟨z,hz⟩ := Y.pair m.inverse n.inverse
  refine ⟨d,⟨Y.support.mp (by rw [hd]; exact n.corner.mul m.corner),
    ⟨z,Y.support.mp (by rw [hz]; exact m.support.mul n.support),?_,?_⟩,?_⟩,hd⟩
  · apply Y.inj
    rw [map_mul,hd,hz,mul_assoc,← mul_assoc (p.ψ w),m.wv,n.support.1,n.wv]
  · apply Y.inj
    rw [map_mul,hz,hd,mul_assoc,← mul_assoc n.v,n.vw,m.corner.1,m.vw]
  · intro x hx
    apply Y.inj
    rw [map_mul,map_mul,hd]
    exact p.defect_commutes h x hx

end EvenChange

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
