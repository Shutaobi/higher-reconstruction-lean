import HigherReconstruction.DiagonalBRTVActualKoszulReductionR31

/-! Every genuine strict map to the restriction of an actual bounded
R-complex factors through the *same* ε/F quotient. The strict arrow
is read back on the termwise quotient projection, not replaced by a
cohomologous or unrelated R-arrow. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalTower BoundedCoh KoszulBounded31 CategoryTheory
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
variable {A : KoszulBounded31 F} {B : BoundedCoh R}
variable (f : A ⟶ nativeKoszulObj31 s B)

theorem nativeKoszulReductionFactor_kills31 (i : ℤ) :
    nativeKoszulReductionRel31 A i ≤ LinearMap.ker (f.val.app i) := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  change f.val.app i (F • x + actualKoszulHPrev31 A i y) = 0
  have hh : actualKoszulHPrev31 (nativeKoszulObj31 s B) i (f.val.app (i+1) y) = 0 := by
    change castComponent (restrictNativeBounded31 s B) (preDegree i (-1)) 0 = 0
    exact map_zero _
  rw [map_add,map_smul,restrictNativeF_acts_zero31,nativeKoszulChain_hPrev31,hh,add_zero]

def nativeKoszulReductionFactorTerm31 (i : ℤ) :
    (nativeKoszulReductionBoundedR31 s A).cochain.X i →ₗ[R] B.cochain.X i := by
  letI : Module (P k I) (B.cochain.X i) := Module.compHom _ s.π.toRingHom
  exact nativeFibreAnnihilatedOut31 s (N:=B.cochain.X i) (nativeKoszulReductionP_Fzero31 A i)
    ((nativeKoszulReductionRel31 A i).liftQ (f.val.app i) (nativeKoszulReductionFactor_kills31 s f i))

def nativeKoszulReductionFactor31 : nativeKoszulReductionBoundedR31 s A ⟶ B :=
  ⟨nativeKoszulReductionFactorTerm31 s f,by
    intro i z
    obtain ⟨x,rfl⟩ := nativeKoszulReductionProjectionP_surj31 A i z
    exact f.val.comm i x⟩

theorem nativeKoszulReductionFactor_read31 :
    nativeKoszulReductionUnit31 s A ≫ nativeKoszulHom31 s (nativeKoszulReductionFactor31 s f) = f := by
  apply hom_ext31
  intro i x
  rfl

#print axioms nativeKoszulReductionFactor_kills31
#print axioms nativeKoszulReductionFactor31
#print axioms nativeKoszulReductionFactor_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
