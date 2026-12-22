import HigherReconstruction.HHBlockLift

/-!
# Retagging a dg algebra by the specified H⁰ isomorphism

The target model is kept literally unchanged except for its map to
the common H⁰ algebra.  We fix the direction once: a class r in R
acts as φ(r) in S; an S-valued projection is postcomposed by φ⁻¹.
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


def model (N : Model k B S) : Model k B R where
  g := N.g
  u := N.u
  m := N.m
  proj := φ.symm.toLinearMap.comp N.proj
  nonpos := N.nonpos
  grade := N.grade
  unitGrade := N.unitGrade
  unitUnary := N.unitUnary
  unitLeft := N.unitLeft
  unitRight := N.unitRight
  unitHigher := N.unitHigher
  projUnit := by change φ.symm (N.proj _) = 1; rw [N.projUnit,map_one]
  projGrade a ha := by change φ.symm (N.proj _) = 0; rw [N.projGrade a ha,map_zero]
  projUnary a := by change φ.symm (N.proj _) = 0; rw [N.projUnary a,map_zero]
  projPair a b ha hb := by
    change φ.symm (N.proj _) = -(φ.symm (N.proj _) * φ.symm (N.proj _))
    rw [N.projPair a b ha hb,map_neg,map_mul]
  square := N.square

def dg (P : DGSide U Q) : DGSide (model φ U) Q where
  unsuspend := P.unsuspend
  π := φ.symm.toAlgHom.comp P.π
  proj x := congrArg φ.symm (P.proj x)
  one := P.one
  binary := P.binary
  higher := P.higher

def transition (t : Transition N U) : Transition (model φ N) (model φ U) where
  f := t.f
  grade := t.grade
  strict := t.strict
  id0 a ha := congrArg φ.symm (t.id0 a ha)
  amap := t.amap

theorem coordinates (c : Function.Bijective N.zeroCoordinates) :
    Function.Bijective (model φ N).zeroCoordinates :=
  φ.symm.bijective.comp c

theorem quasi (t : Transition N U)
    (qi : Function.Bijective (Unary.onH (N.d₁_unary U t.amap))) :
    Function.Bijective (Unary.onH ((model φ N).d₁_unary (model φ U) (transition φ t).amap)) :=
  qi

def Realizes (M : Model k A R) (N : Model k B S) (f : Arrays k A B) : Prop :=
  ∀ a, M.g a = -1 → N.proj (f [a]) = φ (M.proj (Finsupp.single a 1))

theorem realizes_iff (f : Arrays k A B) :
    Realizes φ M N f ↔ M.UnaryOnH0 (model φ N) f := by
  constructor
  · intro h a ha
    exact (congrArg φ.symm (h a ha)).trans (φ.symm_apply_apply _)
  · intro h a ha
    exact (φ.apply_symm_apply _).symm.trans (congrArg φ (h a ha))

theorem realizes_unique (ψ : R ≃ₐ[k] S) {f : Arrays k A B}
    (hp : Realizes φ M N f) (hq : Realizes ψ M N f)
    (coords : Function.Bijective M.zeroCoordinates) : φ = ψ := by
  have onto : Function.Surjective M.proj := by
    intro x
    obtain ⟨u,hu⟩ := coords.surjective x
    exact ⟨u.val,hu⟩
  have e : φ.toLinearMap = ψ.toLinearMap :=
    proj_ext onto _ _ fun a ha => (hp a ha).symm.trans (hq a ha)
  exact AlgEquiv.ext fun x => LinearMap.congr_fun e x

end HigherReconstruction.HHPrimitive.Rebase
