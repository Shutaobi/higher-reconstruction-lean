import HigherReconstruction.DiagonalBRTVTestPrecomposeClosed31
import HigherReconstruction.DiagonalBRTVMarkedConeClass31
import HigherReconstruction.DiagonalBRTVIdentity

/-! A represented cone over the original H⁰ class remains the same
object over composition with an invertible H⁰ arrow. Lift an
actual closed representative of the isomorphism; no changed cone
predicate is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (pick cls_pick)
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {U X Y Z : S}

theorem coneOverClass_precompose_invertible31 (f : L.Hom X Y 0) (u : L.Hom U X 0)
    (hf : L.ConeOverClass31 f Z) (hu : L.Invertible u) :
    L.ConeOverClass31 (L.comp (zero_add (0:ℤ)) f u) Z := by
  obtain ⟨c,hcf,hc⟩ := hf
  obtain ⟨v,huv,hvu⟩ := hu
  let m : L.Match U X :=
    ⟨pick _ _ u,pick _ _ v,by simpa only [degreeZero,cls_pick] using huv,
      by simpa only [degreeZero,cls_pick] using hvu⟩
  have hm : degreeZero m.f = u := cls_pick _
  refine ⟨c.precomposeClosed31 m.f,?_,c.precomposeClosed_represents31 hc m⟩
  calc
    _ = L.comp (zero_add (0:ℤ)) (degreeZero c.f) (degreeZero m.f) :=
      (L.comp_cls (zero_add (0:ℤ)) c.f m.f).symm
    _ = _ := by rw [hcf,hm]

#print axioms coneOverClass_precompose_invertible31
end HigherReconstruction.PointRecovery.Morita.Table
end
