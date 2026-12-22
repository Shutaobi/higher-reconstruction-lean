import HigherReconstruction.D5GeoFold

/-! §8.3, corner generators. An even change sends an invertible odd
element in the marked corner to another such element, provided the target
corner has an odd unit of its own. No cancellation of dimension or
semisimplicity is involved: left and right divisibility suffice. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

def Supported {A : Type u} [Ring A] (e x : A) : Prop := e*x=x ∧ x*e=x

theorem Supported.mul {A : Type u} [Ring A] {e x y : A}
    (hx : Supported e x) (hy : Supported e y) : Supported e (x*y) :=
  ⟨by rw [← mul_assoc,hx.1],by rw [mul_assoc,hy.2]⟩

theorem Fold.support (X : Fold K R W) {e x : R} :
    Supported (X.i e) (X.i x) ↔ Supported e x := by
  unfold Supported
  rw [← map_mul,← map_mul,X.inj.eq_iff,X.inj.eq_iff]

structure OddUnit (X : Fold K R W) (e : R) (w : W) where
  odd : w ∈ X.B
  corner : Supported (X.i e) w
  v : W
  inverse : v ∈ X.B
  support : Supported (X.i e) v
  vw : v*w = X.i e
  wv : w*v = X.i e

namespace OddUnit
variable {e : R} {w : W} (h : OddUnit X e w)

def symm : OddUnit X e h.v := ⟨h.inverse,h.support,w,h.odd,h.corner,h.wv,h.vw⟩

include h in
theorem left_gen {b : W} (hb : b ∈ X.B) (hc : Supported (X.i e) b) :
    ∃ a : R, Supported e a ∧ X.i a*w=b := by
  obtain ⟨a,ha⟩ := X.pair hb h.inverse
  have h' : X.i a*w=b := by rw [ha,mul_assoc,h.vw,hc.2]
  exact ⟨a,(X.support).mp (by rw [ha]; exact hc.mul h.support),h'⟩

include h in
theorem right_gen {b : W} (hb : b ∈ X.B) (hc : Supported (X.i e) b) :
    ∃ a : R, Supported e a ∧ w*X.i a=b := by
  obtain ⟨a,ha⟩ := X.pair h.inverse hb
  exact ⟨a,X.support.mp (by rw [ha]; exact h.support.mul hc),
    by rw [ha,← mul_assoc,h.wv,hc.1]⟩

end OddUnit

namespace EvenChange
variable (p : EvenChange X Y φ) {e : R} {w : W}

theorem supported (z : W) : Supported (Y.i (φ e)) (p.ψ z) ↔ Supported (X.i e) z := by
  unfold Supported
  rw [← p.left,← p.right,p.ψ.injective.eq_iff,p.ψ.injective.eq_iff]

theorem preserve_unit (h : OddUnit X e w) {f : W'} (k : OddUnit Y (φ e) f) :
    Nonempty (OddUnit Y (φ e) (p.ψ w)) := by
  obtain ⟨b,hb⟩ := p.ψ.surjective f
  have bo := (p.odd b).mp (hb.symm ▸ k.odd)
  have bc := (p.supported b).mp (hb.symm ▸ k.corner)
  obtain ⟨a,ac,ha⟩ := h.left_gen bo bc
  obtain ⟨d,dc,hd⟩ := h.right_gen bo bc
  have la : Y.i (φ a)*p.ψ w=f := by rw [← p.left,ha,hb]
  have rd : p.ψ w*Y.i (φ d)=f := by rw [← p.right,hd,hb]
  let l := k.v*Y.i (φ a)
  let r := Y.i (φ d)*k.v
  have hl : l*p.ψ w = Y.i (φ e) := by unfold l; rw [mul_assoc,la,k.vw]
  have hr : p.ψ w*r = Y.i (φ e) := by unfold r; rw [← mul_assoc,rd,k.wv]
  have lco : Supported (Y.i (φ e)) l := k.support.mul (by
    exact (p.marked a) ▸ (p.supported _).mpr (X.support.mpr ac))
  have rco : Supported (Y.i (φ e)) r := Supported.mul (by
    exact (p.marked d) ▸ (p.supported _).mpr (X.support.mpr dc)) k.support
  have eq : l=r := by
    calc
      l = l*Y.i (φ e) := lco.2.symm
      _ = Y.i (φ e)*r := by rw [← hr,← mul_assoc,hl,hr]
      _ = r := rco.1
  exact ⟨⟨(p.odd w).mpr h.odd,(p.supported w).mpr h.corner,l,Y.right k.inverse _,
    lco,hl,by rw [eq,hr]⟩⟩

end EvenChange

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
