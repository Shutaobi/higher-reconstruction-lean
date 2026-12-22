import HigherReconstruction.DiagonalWalkTableHomLiftInsideFace31
import HigherReconstruction.DiagonalWalkTableHomLiftCollapseFace31
import HigherReconstruction.DiagonalWalkTableHomLiftFrontFace31
import HigherReconstruction.DiagonalWalkTableHomLiftFinalFace31

/-! The prefix in the original signed differential is lowered with
all of its homogeneous letters. This is the full native finite scan
on one word, not a bound on the length of the input cochain. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open TableHomLift31
universe u v w
variable {k : Type u} [Field k] {S : Type w} (L : Table.{u,v,w} k S)
variable {x y z d : S} {p r n : ℤ}

theorem homLiftTermsUp_following31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (a : ((liftTable L).hom d y).X p)
    (w : Walk (liftTable L) x d) (h : v.deg+(p-1+w.deg)+r+1=n) :
    following (homLiftTermsUp31 L f) v a w h =
      componentEquiv (L.hom x z) n
        (following f (homLiftWalkDown31 L v) ((componentEquiv (L.hom d y) p).symm a)
          (homLiftWalkDown31 L w) (by simpa only [homLiftWalkDown_deg31] using h)) := by
  cases w with
  | nil => exact homLiftTermsUp_final31 L f v a h
  | cons b w => exact homLiftTermsUp_collapse31 L f v a b w h

theorem homLiftTermsUp_scan31 (f : TermsAt L r)
    (v : Walk (liftTable L) y z) (w : Walk (liftTable L) x y)
    (h : v.deg+w.deg+r+1=n) :
    scan (homLiftTermsUp31 L f) v w h =
      componentEquiv (L.hom x z) n
        (scan f (homLiftWalkDown31 L v) (homLiftWalkDown31 L w)
          (by simpa only [homLiftWalkDown_deg31] using h)) := by
  induction w with
  | nil =>
    have h₀ : (homLiftWalkDown31 L v).deg+0+r+1=n := by
      simpa only [homLiftWalkDown_deg31,deg_nil] using h
    change scan (homLiftTermsUp31 L f) v (.nil x) h =
      componentEquiv (L.hom x z) n (scan f (homLiftWalkDown31 L v) (.nil x) h₀)
    rw [scan_nil,scan_nil,map_zero]
  | @cons d y p a w ih =>
    let v₀ := homLiftWalkDown31 L v
    let w₀ := homLiftWalkDown31 L w
    let a₀ := (componentEquiv (L.hom d y) p).symm a
    have h₀ : v₀.deg+(p-1+w₀.deg)+r+1=n := by
      simpa only [v₀,w₀,homLiftWalkDown_deg31,deg_cons] using h
    change scan (homLiftTermsUp31 L f) v (.cons a w) h =
      componentEquiv (L.hom x z) n (scan f v₀ (.cons a₀ w₀) h₀)
    rw [scan_cons,scan_cons,homLiftTermsUp_inside31,homLiftTermsUp_following31,ih,map_add,map_add]
    let E : (L.hom x z).X n → ((liftTable L).hom x z).X n :=
      fun b => componentEquiv (L.hom x z) n b
    let c : ((liftTable L).hom x z).X n :=
      E (inside f v₀ a₀ w₀ h₀) + E (following f v₀ a₀ w₀ h₀)
    let v₁ := homLiftWalkDown31 L (v.append (.cons a (.nil d)))
    let v₂ := v₀.append (.cons a₀ (.nil d))
    have hv : v₁ = v₂ :=
      (homLiftWalkDown_append31 L v (.cons a (.nil d))).trans
        (congrArg (fun b => v₀.append b) (homLiftWalkDown_cons31 L a (.nil d)))
    have e₂ : v₂.deg+w₀.deg+r+1=n := by
      dsimp only [v₂]
      rw [deg_append,deg_cons,deg_nil]
      omega
    have e₁ : v₁.deg+w₀.deg+r+1=n :=
      (congrArg (fun b : Walk L d z => b.deg+w₀.deg+r+1) hv).trans e₂
    change c + E (scan f v₁ w₀ e₁) = c + E (scan f v₂ w₀ e₂)
    exact congrArg (fun b : (L.hom x z).X n => c + E b)
      (scan_congr f w₀ (h:=e₁) (h':=e₂) hv)

#print axioms homLiftTermsUp_following31
#print axioms homLiftTermsUp_scan31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
