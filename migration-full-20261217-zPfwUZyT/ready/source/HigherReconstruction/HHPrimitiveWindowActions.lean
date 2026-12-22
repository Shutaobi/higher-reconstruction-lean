import HigherReconstruction.HHPrimitiveWindow
import HigherReconstruction.HHPrimitiveWindowTop

/-!
# §4: the stage's actual degree-q bimodule

The enveloping algebra action is transported along the bijective
projection on the q-layer. Its agreement with the two suspended
binary operations is proved from the projection's Taylor equations.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}

namespace Cut

section Transfer
variable {Y : Type u} [AddCommGroup Y] [Module k Y]
  [Module (Env k R) X] [IsScalarTower k (Env k R) X] (e : X ≃ₗ[k] Y)

def transfer (R : Type u) [Ring R] [Algebra k R] [Module (Env k R) X] :
    Module (Env k R) Y where
  smul a y := e (a • e.symm y)
  one_smul y := by
    change e ((1 : Env k R) • e.symm y) = y
    rw [one_smul,e.apply_symm_apply]
  mul_smul a b y := by
    change e ((a*b) • e.symm y) = e (a • e.symm (e (b • e.symm y)))
    rw [mul_smul,e.symm_apply_apply]
  smul_zero a := by
    change e (a • e.symm 0) = 0
    rw [map_zero,smul_zero,map_zero]
  smul_add a x y := by
    change e (a • e.symm (x+y)) = e (a • e.symm x) + e (a • e.symm y)
    rw [map_add,smul_add,map_add]
  add_smul a b y := by
    change e ((a+b) • e.symm y) = e (a • e.symm y) + e (b • e.symm y)
    rw [add_smul,map_add]
  zero_smul y := by
    change e ((0 : Env k R) • e.symm y) = 0
    rw [zero_smul (Env k R) (e.symm y),map_zero]

theorem transfer_tower :
    letI := transfer e R
    IsScalarTower k (Env k R) Y := by
  letI := transfer e R
  constructor
  intro c a y
  change e ((c • a) • e.symm y) = c • e (a • e.symm y)
  rw [smul_assoc,map_smul]
end Transfer

variable (M : Model k A R) (m : ∀ a, M.m [a] = 0) (h : q ≤ -1)

def top : Top k M.g q ≃ₗ[k] Top k (model M m h).g q :=
  LinearEquiv.ofBijective _ (window M m h).top_bijective

theorem out_top (x : Top k M.g q) :
    out k (model M m h).g q (top M m h x) =
      unary (down k M.g q) (out k M.g q x) := rfl

theorem down_unit (b : Index M.g q) :
    unary (down k M.g q) (Finsupp.single b.val 1) = Finsupp.single b 1 := by
  rw [unary_single]
  exact clip_single M.g q b.val b.property 1

theorem proj_single (b : Index M.g q) :
    (model M m h).proj (Finsupp.single b 1) = M.proj (Finsupp.single b.val 1) := by
  change M.proj (raw k M.g q (Finsupp.single b 1)) = _
  rw [raw_single]

variable [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]

theorem source (a₁ : SourceActions M q) :
    letI := transfer (top M m h) R
    letI := transfer_tower (R := R) (top M m h)
    SourceActions (model M m h) q := by
  let e := top M m h
  letI := transfer e R
  letI := transfer_tower (R := R) e
  have bin := unary_product m (minimal M m h) (projection M m h).grade (projection M m h).amap
  change ∀ x y, unary (down k M.g q) (targetPair M.g M.m x y) =
    targetPair (model M m h).g (model M m h).m (unary (down k M.g q) x)
      (unary (down k M.g q) y) at bin
  refine ⟨proj_onto M m h a₁.onto,?_,?_⟩
  · intro b hb y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [proj_single]
    change targetPair (model M m h).g (model M m h).m _ (out k (model M m h).g q (top M m h x)) =
      out k (model M m h).g q (top M m h ((actions k R (Top k M.g q)).left
        (M.proj (Finsupp.single b.val 1)) (e.symm (e x))))
    rw [e.symm_apply_apply,out_top,out_top,← a₁.left b.val hb,bin,down_unit]
  · intro b hb y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [proj_single]
    change targetPair (model M m h).g (model M m h).m (out k (model M m h).g q (top M m h x)) _ =
      out k (model M m h).g q (top M m h ((actions k R (Top k M.g q)).right
        (M.proj (Finsupp.single b.val 1)) (e.symm (e x))))
    rw [e.symm_apply_apply,out_top,out_top,← a₁.right b.val hb,bin,down_unit]

#print axioms transfer_tower
#print axioms top
#print axioms source
end Cut
end HigherReconstruction.HHPrimitive

