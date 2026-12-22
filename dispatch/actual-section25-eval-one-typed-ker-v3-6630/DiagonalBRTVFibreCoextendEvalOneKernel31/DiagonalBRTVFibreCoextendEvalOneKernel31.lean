import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneRaw31

/-! Realize the raw evaluation read by the literal same-π counit. Its
source is the restriction of the actual coextension, with its own action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

abbrev actualFibreCoextendRestricted31 (s : Fibre k R F) (J : ModuleCat.{u} S) :
    ModuleCat.{u} S :=
  (ModuleCat.restrictScalars.{u,u,u} s.π.toRingHom).obj
    ((ModuleCat.coextendScalars.{u,u,u} s.π.toRingHom).obj J)

def actualFibreCoextendEvalOne31 (s : Fibre k R F) (J : ModuleCat.{u} S) :
    actualFibreCoextendRestricted31 s J →ₗ[S] J :=
  ((ModuleCat.restrictCoextendScalarsAdj.{u,u,u} s.π.toRingHom).counit.app J).hom

theorem actualFibreCoextendEvalOne_apply31 (s : Fibre k R F) (J : ModuleCat.{u} S)
    (g : actualFibreCoextendRestricted31 s J) :
    actualFibreCoextendEvalOne31 s J g =
      (show actualFibreRestrictedSelf31 s →ₗ[S] J from g) (1 : R) := rfl

theorem actualFibreCoextendEvalOne_range31 (s : Fibre k R F) (J : ModuleCat.{u} S) :
    LinearMap.range (actualFibreCoextendEvalOne31 s J) =
      LinearMap.ker (LinearMap.lsmul S J F) := by
  ext x
  change (∃ g : actualFibreCoextendRestricted31 s J, actualFibreCoextendEvalOne31 s J g = x)
    ↔ F • x = 0
  constructor
  · rintro ⟨g, hg⟩
    exact (actualFibreCoextendRaw_evalOne_iff31 s J x).mp
      ⟨(show actualFibreRestrictedSelf31 s →ₗ[S] J from g),
        (actualFibreCoextendEvalOne_apply31 s J g).symm.trans hg⟩
  · intro hx
    obtain ⟨g, hg⟩ := (actualFibreCoextendRaw_evalOne_iff31 s J x).mpr hx
    let g' : actualFibreCoextendRestricted31 s J := g
    exact ⟨g', (actualFibreCoextendEvalOne_apply31 s J g').trans hg⟩

theorem actualFibreCoextendEvalOne_injective31 (s : Fibre k R F) (J : ModuleCat.{u} S) :
    Function.Injective (actualFibreCoextendEvalOne31 s J) := by
  intro g h e
  exact actualFibreCoextendRaw_evalOne_injective31 s J
    ((actualFibreCoextendEvalOne_apply31 s J g).symm.trans
      (e.trans (actualFibreCoextendEvalOne_apply31 s J h)))

#print axioms actualFibreCoextendEvalOne_apply31
#print axioms actualFibreCoextendEvalOne_range31
#print axioms actualFibreCoextendEvalOne_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
