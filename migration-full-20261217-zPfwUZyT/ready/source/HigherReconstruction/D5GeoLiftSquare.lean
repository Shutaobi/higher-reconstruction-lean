import HigherReconstruction.D5GeoParityCorner
import HigherReconstruction.D5GeoNakayama

/-!
Work in the ambient ring by adjoining the complementary idempotent to
the square. Invertibility downstairs therefore lifts just as for an
ordinary unit. Left and right inverse formulas are kept separate
until their equality is proved; in particular w need not be central.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
universe u
variable {K R S W W' : Type u} [Field K]
    [Ring R] [Algebra K R] [Ring S] [Algebra K S]
    [Ring W] [Algebra K W] [Ring W'] [Algebra K W']
    {X : Fold K R W} {Y : Fold K S W'} {φ : R ≃ₐ[K] S}

open Parity
namespace Fold

theorem square_padding {e w : W} (idem : e*e=e) {v : W}
    (hw : Supported e w) (hv : Supported e v) (h : w*v=e) :
    (w*w+(1-e))*(v*v+(1-e))=1 := by
  have p : w*w*(v*v)=e := by rw [← mul_assoc,mul_assoc w w,h,hw.2,h]
  rw [add_mul,mul_add,mul_add,p,mul_sub,mul_one,(hw.mul hw).2,sub_self,
    sub_mul,one_mul,(hv.mul hv).1,sub_self,sub_mul,one_mul,mul_sub,mul_one,
    idem,sub_self,sub_zero,zero_add,add_zero,add_sub_cancel]

theorem unit_square {e a : R} {w : W} (idem : e*e=e)
    (g : OddUnit X e w) (ha : X.i a=w*w) : IsUnit (a+(1-e)) := by
  obtain ⟨b,hb⟩ := X.pair g.inverse g.inverse
  have ie : X.i e*X.i e=X.i e := by rw [← map_mul,idem]
  apply isUnit_iff_exists.mpr
  refine ⟨b+(1-e),X.inj ?_,X.inj ?_⟩
  · simp only [map_mul,map_add,map_sub,map_one,ha,hb]
    exact square_padding ie g.corner g.support g.wv
  · simp only [map_mul,map_add,map_sub,map_one,ha,hb]
    exact square_padding ie g.support g.corner g.vw

theorem of_unit_square {e a : R} {w : W} (idem : e*e=e)
    (m : w ∈ X.B) (hw : Supported (X.i e) w) (ha : X.i a=w*w) (u : IsUnit (a+(1-e))) :
    Nonempty (OddUnit X e w) := by
  obtain ⟨b,hb,hb'⟩ := isUnit_iff_exists.mp u
  have ie : X.i e*X.i e=X.i e := by rw [← map_mul,idem]
  have left : X.i (a+(1-e))*X.i e = w*w := by
    rw [map_add,map_sub,map_one,ha,add_mul,(hw.mul hw).2,sub_mul,one_mul,ie,sub_self,add_zero]
  have right : X.i e*X.i (a+(1-e)) = w*w := by
    rw [map_add,map_sub,map_one,ha,mul_add,(hw.mul hw).1,mul_sub,mul_one,ie,sub_self,add_zero]
  have l : X.i b*w*w=X.i e := by
    rw [mul_assoc,← left,← mul_assoc,← map_mul,hb',map_one,one_mul]
  have r : w*(w*X.i b)=X.i e := by
    rw [← mul_assoc,← right,mul_assoc,← map_mul,hb,map_one,mul_one]
  have same : X.i b*w = w*X.i b := by
    calc
      _ = X.i b*w*X.i e := by rw [mul_assoc,hw.2]
      _ = X.i e*(w*X.i b) := by rw [← r,← mul_assoc,l,r]
      _ = _ := by rw [← mul_assoc,hw.1]
  exact ⟨⟨m,hw,X.i b*w,X.left _ m,
    ⟨by rw [same,← mul_assoc,hw.1],by rw [mul_assoc,hw.2]⟩,l,by rw [same,r]⟩⟩

theorem lift_unit {ρ : Special X Y} {e : R} {w : W} (idem : e*e=e)
    (units : ∀ a : R, IsUnit (ρ.f a) → IsUnit a)
    (m : w ∈ X.B) (hw : Supported (X.i e) w) (g : OddUnit Y (ρ.f e) (ρ.r w)) :
    Nonempty (OddUnit X e w) := by
  obtain ⟨a,ha⟩ := X.pair m m
  refine of_unit_square idem m hw ha (units _ ?_)
  rw [map_add,map_sub,map_one]
  exact unit_square (by rw [← map_mul,idem]) g (by rw [← ρ.square,ha,map_mul])

end Fold

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
