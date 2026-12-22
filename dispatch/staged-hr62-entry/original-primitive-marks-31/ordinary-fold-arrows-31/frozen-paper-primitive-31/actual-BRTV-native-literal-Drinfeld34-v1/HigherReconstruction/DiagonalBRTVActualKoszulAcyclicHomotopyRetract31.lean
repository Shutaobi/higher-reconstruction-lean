import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31
import HigherReconstruction.DiagonalBRTVActualKoszulCylinderSigns31

/-! Acyclicity of the original underlying finite K complex is invariant
under a genuine strict degree −1 homotopy retract. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem nativeKoszulAcyclic_of_strictHomotopyRetract31
    (f : A ⟶ B) (g : B ⟶ A) (hr : nativeKoszulHomotopyRel31 F (f ≫ g) (𝟙 A))
    (ha : Acyclic B.base.cochain) : Acyclic A.base.cochain := by
  intro n x hx
  obtain ⟨y,hy⟩ := ha n (f.val.app (n+1) x) (by rw [f.val.comm,hx,map_zero])
  obtain ⟨η,hη,_⟩ := hr
  have h := nativeNegativeFromShift_d31 η (f ≫ g) (𝟙 A) hη n x
  rw [hx,map_zero,add_zero] at h
  change A.base.cochain.d n (nativeNegativeFromShift31 η n x) =
    g.val.app (n+1) (f.val.app (n+1) x) - x at h
  refine ⟨g.val.app n y - nativeNegativeFromShift31 η n x,?_⟩
  rw [map_sub,g.val.comm,hy,h,sub_sub_cancel]

#print axioms nativeKoszulAcyclic_of_strictHomotopyRetract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
