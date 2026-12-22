import HigherReconstruction.DiagonalBRTVNativeConeTestRightNaturality31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31

/-! The two actual representing objects of a fixed mapping cone
are isomorphic in H⁰. The inverse representatives come from the
two given quasi checks and their real right-composition naturality. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (onH onH_bij pick cls_pick)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y Z Z' : S}

theorem Test.match_of_sameClosed31 (c : L.Test X Y Z) (c' : L.Test X Y Z')
    (ef : c'.f = c.f) (hc : c.represents) (hc' : c'.represents) : Nonempty (L.Match Z Z') := by
  obtain ⟨f,i,a,da⟩ := c
  obtain ⟨f',i',b,db⟩ := c'
  change f' = f at ef
  subst f'
  let c : L.Test X Y Z := ⟨f,i,a,da⟩
  let c' : L.Test X Y Z' := ⟨f,i',b,db⟩
  have hc0 : c.represents := hc
  have hc1 : c'.represents := hc'
  obtain ⟨x,hx⟩ := (onH_bij _ (hc0 Z) 0).surjective (L.ident Z)
  obtain ⟨y,hy⟩ := (onH_bij _ (hc1 Z') 0).surjective (L.ident Z')
  let g : L.ZMap Z Z' 0 := pick _ _ (onH (c'.check Z) 0 x)
  let h : L.ZMap Z' Z 0 := pick _ _ (onH (c.check Z') 0 y)
  have eg : degreeZero g = onH (c'.check Z) 0 x := cls_pick _
  have eh : degreeZero h = onH (c.check Z') 0 y := cls_pick _
  have ex : onH (conePostRightClosedChain31 f g) 0 y = x := by
    apply (onH_bij _ (hc1 Z) 0).injective
    calc
      _ = L.comp (zero_add (0:ℤ)) (onH (c'.check Z') 0 y) (degreeZero g) := c'.onH_rightClosed31 g y
      _ = _ := by rw [hy,(unitH (degreeZero g)).1,eg]
  have ey : onH (conePostRightClosedChain31 f h) 0 x = y := by
    apply (onH_bij _ (hc0 Z') 0).injective
    calc
      _ = L.comp (zero_add (0:ℤ)) (onH (c.check Z) 0 x) (degreeZero h) := c.onH_rightClosed31 h x
      _ = _ := by rw [hx,(unitH (degreeZero h)).1,eh]
  refine ⟨⟨g,h,?_,?_⟩⟩
  · calc
      _ = onH (c.check Z) 0 (onH (conePostRightClosedChain31 f g) 0 y) :=
        by rw [eh]; exact (c.onH_rightClosed31 g y).symm
      _ = _ := by rw [ex]; exact hx
  · calc
      _ = onH (c'.check Z') 0 (onH (conePostRightClosedChain31 f h) 0 x) :=
        by rw [eg]; exact (c'.onH_rightClosed31 h x).symm
      _ = _ := by rw [ey]; exact hy

theorem coneOverClass_match31 (x : L.Hom X Y 0)
    (h : L.ConeOverClass31 x Z) (h' : L.ConeOverClass31 x Z') : Nonempty (L.Match Z Z') := by
  obtain ⟨c,hc,hr⟩ := h
  have hb : L.ConeOverClass31 (degreeZero c.f) Z' := hc.symm ▸ h'
  obtain ⟨c',ec',hr'⟩ := (coneOverClass31_hasCone c.f Z').mp hb
  exact c.match_of_sameClosed31 c' ec' hr hr'

#print axioms Test.match_of_sameClosed31
#print axioms coneOverClass_match31
end HigherReconstruction.PointRecovery.Morita.Table
end
