import HigherReconstruction.HHCellBinary

/-!
# The minimal layer is the same left R-module as H^(q+1)(Q)

First check the action on two individual basis letters using the
explicit degree-two Taylor correction. Extend k-linearly in the
second input and then through the surjection M.proj in the first.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Layer
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone

universe u
variable {k R Q A B : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q) (t : Transition M N)
  (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (q : ℤ)

variable {q}
  [Module (Env k R) (Top k M.g q)] [IsScalarTower k (Env k R) (Top k M.g q)]
  (a₁ : SourceActions M q) (hP : HHSemi.Presents P)

def scalarLift (a : A) (ha : M.g a = -1) : P.weight 0 :=
  ⟨P.unsuspend (t.f [a]),by
    apply P.weight_vec
    intro b hb
    have h := t.grade [a] (by simp) b hb
    simp only [degree,List.map_singleton,List.sum_singleton,ha] at h
    omega⟩

theorem scalarLift_apply (a : A) (ha : M.g a = -1) :
    P.π (scalarLift P t a ha).val = M.proj (Finsupp.single a 1) :=
  (P.proj _).trans (t.id0 a ha)

include a₁ in
theorem onH_atom (a : A) (ha : M.g a = -1) (b : A) (hb : M.g b = q) :
    onH P t hm q ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1))
      (basisQ k M.g q b hb)) =
    HHSemi.leftCohom P (q+1) (scalarLift P t a ha)
      (onH P t hm q (basisQ k M.g q b hb)) := by
  rw [onH_apply,onH_apply,HHSemi.left_apply,← sub_eq_zero,← map_sub,HHSemi.cls_zero]
  refine ⟨correction P t a b,?_,?_⟩
  · rw [show q+1-1 = M.g a+M.g b+1 by omega]
    exact correction_grade P t a b
  · change _ = (lift P t hm q _).val - P.unsuspend (t.f [a]) *
        (lift P t hm q (basisQ k M.g q b hb)).val
    rw [lift_apply,← a₁.left a ha, lift_atom]
    exact binary P t hm a b

include a₁ in
theorem onH_left (a : A) (ha : M.g a = -1) (x : Top k M.g q) :
    onH P t hm q ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1)) x) =
    HHSemi.leftCohom P (q+1) (scalarLift P t a ha) (onH P t hm q x) := by
  let L := (onH P t hm q).comp ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1)))
  let H := (HHSemi.leftCohom P (q+1) (scalarLift P t a ha)).comp (onH P t hm q)
  exact LinearMap.congr_fun (top_ext L H (onH_atom P t hm a₁ a ha)) x

include a₁ in
theorem onH_smul (r : R) (x : Top k M.g q) :
    letI := hP.leftModule (q+1)
    (onH P t hm q ((actions k R (Top k M.g q)).left r x) : hP.Graded (q+1)) =
      r • (onH P t hm q x : hP.Graded (q+1)) := by
  letI := hP.leftModule (q+1)
  letI := hP.tower (q+1)
  let L := (onH P t hm q).comp ((actions k R (Top k M.g q)).left.flip x)
  let H : R →ₗ[k] hP.Graded (q+1) := {
    toFun r := r • (onH P t hm q x : hP.Graded (q+1))
    map_add' r s := add_smul _ _ _
    map_smul' c r := smul_assoc c r (onH P t hm q x : hP.Graded (q+1)) }
  refine LinearMap.congr_fun (show L = H from ?_) r
  apply proj_ext a₁.onto
  intro a ha
  change onH P t hm q ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1)) x)
    = M.proj (Finsupp.single a 1) • (onH P t hm q x : hP.Graded (q+1))
  rw [onH_left P t hm a₁ _ ha,← scalarLift_apply P t a ha,onH_apply,hP.action,HHSemi.left_apply]

def equivLeft (a₁ : SourceActions M q) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) :
    letI := leftModule k R (Top k M.g q)
    Top k M.g q ≃ₗ[R] hP.Graded (q+1) := by
  letI := leftModule k R (Top k M.g q)
  let l : Top k M.g q →ₗ[R] hP.Graded (q+1) :=
    { toFun := onH P t hm q
      map_add' := map_add _
      map_smul' := onH_smul P t hm a₁ hP }
  exact LinearEquiv.ofBijective l ⟨onH_injective P t hm qi q,onH_surjective P t hm qi q⟩

include hm qi a₁ in
theorem top_finite (hq : q ≤ -2) (fg : ∀ i : ℤ, i < 0 → Module.Finite R (hP.Graded i)) :
    letI := leftModule k R (Top k M.g q)
    Module.Finite R (Top k M.g q) := by
  letI := leftModule k R (Top k M.g q)
  haveI := fg (q+1) (by omega)
  exact Module.Finite.equiv (equivLeft P t hm hP a₁ qi).symm

end HigherReconstruction.HHPrimitive.Layer
