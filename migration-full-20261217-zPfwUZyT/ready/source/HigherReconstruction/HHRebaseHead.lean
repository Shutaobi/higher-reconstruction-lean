import HigherReconstruction.HHRebaseRad

/-!
# Restriction commutes with the actual head quotient

The induced identification sends the class of x to the class of x,
not to unspecified coordinates selected by an existence proof.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable (X : Type u) [AddCommGroup X] [Module (Env k S) X]

def headClass :
    letI := restriction (env φ) X
    letI := restriction (env φ) (Head k S X)
    X →ₗ[Env k R] Head k S X := by
  letI := restriction (env φ) X
  letI := restriction (env φ) (Head k S X)
  exact {
    toFun := (bimRad k S X).mkQ
    map_add' := (bimRad k S X).mkQ.map_add
    map_smul' := fun r x => (bimRad k S X).mkQ.map_smul (env φ r) x }

def headMap :
    letI := restriction (env φ) X
    letI := restriction (env φ) (Head k S X)
    Head k R X →ₗ[Env k R] Head k S X := by
  letI := restriction (env φ) X
  letI := restriction (env φ) (Head k S X)
  exact (bimRad k R X).liftQ (headClass φ X) (fun x h =>
    (Submodule.Quotient.mk_eq_zero _).mpr ((mem_rad φ X x).mp h))

theorem headMap_bijective :
    letI := restriction (env φ) X
    letI := restriction (env φ) (Head k S X)
    Function.Bijective (headMap φ X) := by
  letI := restriction (env φ) X
  letI := restriction (env φ) (Head k S X)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y
    obtain ⟨x,rfl⟩ := (bimRad k R X).mkQ_surjective y
    intro e
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_rad φ X x).mpr ((Submodule.Quotient.mk_eq_zero (bimRad k S X)).mp e))
  · intro y
    obtain ⟨x,rfl⟩ := (bimRad k S X).mkQ_surjective y
    exact ⟨(bimRad k R X).mkQ x,rfl⟩

def headEquiv :
    letI := restriction (env φ) X
    letI := restriction (env φ) (Head k S X)
    Head k R X ≃ₗ[Env k R] Head k S X := by
  letI := restriction (env φ) X
  letI := restriction (env φ) (Head k S X)
  exact LinearEquiv.ofBijective (headMap φ X) (headMap_bijective φ X)

theorem headEquiv_mk (x : X) :
    letI := restriction (env φ) X
    letI := restriction (env φ) (Head k S X)
    headEquiv φ X ((bimRad k R X).mkQ x) = (bimRad k S X).mkQ x := rfl

end HigherReconstruction.HHPrimitive.Rebase
