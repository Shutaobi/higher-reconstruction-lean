import HigherReconstruction.HHRebaseHead
import HigherReconstruction.HHRebaseCohom
import HigherReconstruction.HHPrimitiveCohomHead

/-!
# Compatibility of ordinary dg cohomology and its head

The comparison at the layer is the identity on cycle classes. The
comparison on the head sends a class represented by a cycle to the
same class in the quotient by J(S)H+HJ(S), viewed over R via φ.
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


variable {P : DGSide U Q} (h : HHSemi.Presents P) (p : HHSemi.Presents (dg φ P))

theorem env_action (i : ℤ) (r : Env k R) (v : p.Graded i) :
    p.envAlg i r v = h.envAlg i (env φ r) v := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]; rfl
  | add x y hx hy => rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy]
  | tmul a b =>
    change p.envAlg i (a ⊗ₜ[k] op b.unop) v = h.envAlg i (env φ (a ⊗ₜ[k] op b.unop)) v
    rw [env_tmul]
    exact (left φ h p i a (p.rightAlg i (op b.unop) v)).trans
      (congrArg (h.leftAlg i (φ a)) (right φ h p i b.unop v))

def layerEquiv (i : ℤ) :
    letI := cohomModule p i
    letI := cohomModule h i
    letI := restriction (env φ) (h.Graded i)
    p.Graded i ≃ₗ[Env k R] h.Graded i := by
  letI := cohomModule p i
  letI := cohomModule h i
  letI := restriction (env φ) (h.Graded i)
  let f : p.Graded i →ₗ[Env k R] h.Graded i :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := env_action φ h p i }
  exact LinearEquiv.ofBijective f Function.bijective_id

def layerHead (i : ℤ) :
    letI := cohomModule p i
    letI := cohomModule h i
    letI := restriction (env φ) (Head k S (h.Graded i))
    Head k R (p.Graded i) ≃ₗ[Env k R] Head k S (h.Graded i) := by
  letI := cohomModule p i
  letI := cohomModule h i
  letI := restriction (env φ) (h.Graded i)
  letI := restriction (env φ) (Head k S (h.Graded i))
  exact (Head.congr (layerEquiv φ h p i)).trans (headEquiv φ (h.Graded i))

theorem layerHead_mk (i : ℤ) (v : p.Graded i) :
    letI := cohomModule p i
    letI := cohomModule h i
    letI := restriction (env φ) (Head k S (h.Graded i))
    layerHead φ h p i ((bimRad k R (p.Graded i)).mkQ v) =
      (bimRad k S (h.Graded i)).mkQ v := rfl

end HigherReconstruction.HHPrimitive.Rebase
