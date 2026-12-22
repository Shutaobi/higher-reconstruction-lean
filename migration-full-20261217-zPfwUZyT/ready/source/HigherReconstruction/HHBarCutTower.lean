import HigherReconstruction.HHBarCutProjection

/-!
# §4: the comparison maps between good dg truncations

The direction uses bottom degrees c ≤ b: one discards more at b.
At the common endpoint the map is identity. All comparison maps
are genuine surjective k-algebra maps commuting with the differential.
-/

namespace HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u

variable {k A R Q S T X Y : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring Q] [Algebra k Q] [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  {M : Model k A R} {P : DGSide M Q} {U : RightAct k R S}


variable {B : Type u} {E : Model k B R}

variable (P) (c : ℤ)


variable {c} {b a : ℤ}

noncomputable def cycleMap (h : c ≤ b) (i : ℤ) :
    At.cycles (P.truncW c) (P.truncD c) i →ₗ[k] At.cycles (P.truncW b) (P.truncD b) i :=
  (P.cutMap h).toLinearMap.restrict (by
    intro x hx
    have z : P.truncD c x = 0 := hx.2
    refine ⟨P.cutMap_weight h hx.1,?_⟩
    change P.truncD b (P.cutMap h x) = 0
    rw [← P.cutMap_d h,z,map_zero])

noncomputable def cohomologyMap (h : c ≤ b) (i : ℤ) :
    At.H (P.truncW c) (P.truncD c) i →ₗ[k] At.H (P.truncW b) (P.truncD b) i :=
  (At.boundaries (P.truncW c) (P.truncD c) i).mapQ _ (P.cycleMap h i) (by
    rintro x ⟨y,hy,e⟩
    refine ⟨P.cutMap h y,P.cutMap_weight h hy,?_⟩
    exact (P.cutMap_d h y).symm.trans (congrArg (P.cutMap h) e))

theorem cohomologyMap_mk (h : c ≤ b) (i : ℤ)
    (x : At.cycles (P.truncW c) (P.truncD c) i) :
    P.cohomologyMap h i ((At.boundaries (P.truncW c) (P.truncD c) i).mkQ x) =
      (At.boundaries (P.truncW b) (P.truncD b) i).mkQ (P.cycleMap h i x) := rfl

theorem cohomologyMap_natural (h : c ≤ b) (i : ℤ) (x : At.H P.weight P.dQ i) :
    P.cohomologyMap h i (P.cohomologyProjection c i x) = P.cohomologyProjection b i x := by
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    change P.cohomologyMap h i (P.cohomologyProjection c i ((At.boundaries P.weight P.dQ i).mkQ x)) =
      P.cohomologyProjection b i ((At.boundaries P.weight P.dQ i).mkQ x)
    rw [P.cohomologyProjection_mk,P.cohomologyProjection_mk,P.cohomologyMap_mk]
    apply congrArg
    apply Subtype.ext
    exact P.cutMap_mk h x.val

theorem cohomologyMap_bijective (h : c ≤ b) (i : ℤ) (hi : b ≤ i) :
    Function.Bijective (P.cohomologyMap h i) := by
  let e := (P.cohomologyCut c i (h.trans hi)).symm.trans (P.cohomologyCut b i hi)
  have eq : ⇑(P.cohomologyMap h i) = ⇑e := by
    funext x
    obtain ⟨y,rfl⟩ := (P.cohomologyCut c i (h.trans hi)).surjective x
    rw [show e = (P.cohomologyCut c i (h.trans hi)).symm.trans (P.cohomologyCut b i hi) from rfl,
      LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    exact P.cohomologyMap_natural h i y
  rw [eq]
  exact e.bijective

#print axioms cohomologyMap_bijective
end HigherReconstruction.HHBarMap.DGSide

