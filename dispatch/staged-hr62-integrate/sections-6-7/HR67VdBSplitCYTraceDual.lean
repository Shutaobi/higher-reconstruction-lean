import HigherReconstruction.HR67VdBSplitCYTraceContraction

/-! The two exchanged actions on the inverse of the same split mixed
coevaluation. They are proved on the actual opposite corners, rather
than assumed for the extracted pairing. Nondegeneracy is the
bijectivity of this contraction, not of a separately chosen form. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical BigOperators TensorProduct

universe u
variable {k I X Y : Type u} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

private theorem vdBSplitCYAction_mark
    (A : (I → k) →ₐ[k] Module.End k X) (j : I) (s : I → k) (z : X) :
    A s (A (vdBSplitVertex k j) z) = s j • A (vdBSplitVertex k j) z := by
  calc
    _ = A (s * vdBSplitVertex k j) z :=
      (congrArg (fun g : Module.End k X => g z) (map_mul A s (vdBSplitVertex k j))).symm
    _ = _ := by
      rw [vdBSplitVertex_scalar]
      exact congrArg (fun g : Module.End k X => g z) (map_smul A (s j) (vdBSplitVertex k j))

private theorem vdBSplitCYCorner_exterior
    (L R : (I → k) →ₐ[k] Module.End k X)
    (comm : ∀ s t : I → k, Commute (L s) (R t))
    (i j : I) (s : I → k) (x : vdBChosenCorner L R i j) :
    L s x.val = s i • x.val ∧ R s x.val = s j • x.val := by
  have hm : x.val ∈ LinearMap.range (vdBCornerProjection L R i j) := x.property
  obtain ⟨z, hz⟩ := hm
  rw [← hz]
  change L s (L (vdBSplitVertex k i) (R (vdBSplitVertex k j) z)) =
      s i • L (vdBSplitVertex k i) (R (vdBSplitVertex k j) z) ∧
    R s (L (vdBSplitVertex k i) (R (vdBSplitVertex k j) z)) =
      s j • L (vdBSplitVertex k i) (R (vdBSplitVertex k j) z)
  constructor
  · exact vdBSplitCYAction_mark L i s (R (vdBSplitVertex k j) z)
  · calc
      _ = L (vdBSplitVertex k i) (R s (R (vdBSplitVertex k j) z)) :=
        congrArg (fun g : Module.End k X => g (R (vdBSplitVertex k j) z))
          (comm (vdBSplitVertex k i) s).eq.symm
      _ = L (vdBSplitVertex k i) (s j • R (vdBSplitVertex k j) z) :=
        congrArg (L (vdBSplitVertex k i)) (vdBSplitCYAction_mark R j s z)
      _ = _ := map_smul _ _ _

variable (LX RX : (I → k) →ₐ[k] Module.End k X)
  (LY RY : (I → k) →ₐ[k] Module.End k Y)
  (commX : ∀ s t : I → k, Commute (LX s) (RX t))
  (commY : ∀ s t : I → k, Commute (LY s) (RY t))

include commX commY in
theorem vdBSplitCYTraceCornerContract_dual (i j : I)
    (t : VdBActualReverseCorners LY RY i j ⊗[k] VdBActualForwardCorners LX RX i j)
    (s : I → k) (f : X →ₗ[k] k) :
    LY s (vdBSplitCYTraceCornerContract LX RX LY RY i j t f) =
      vdBSplitCYTraceCornerContract LX RX LY RY i j t (f.comp (RX s)) ∧
    RY s (vdBSplitCYTraceCornerContract LX RX LY RY i j t f) =
      vdBSplitCYTraceCornerContract LX RX LY RY i j t (f.comp (LX s)) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨by simp, by simp⟩
  | tmul y x =>
    have hx := vdBSplitCYCorner_exterior LX RX commX i j s x
    have hy := vdBSplitCYCorner_exterior LY RY commY j i s y
    constructor
    · calc
        _ = f x.val • LY s y.val := by rw [vdBSplitCYTraceCornerContract_tmul, map_smul]
        _ = f x.val • (s j • y.val) := congrArg (fun z : Y => f x.val • z) hy.1
        _ = (s j * f x.val) • y.val :=
          (smul_comm (f x.val) (s j) y.val).trans (mul_smul _ _ _).symm
        _ = f (RX s x.val) • y.val :=
          congrArg (fun z : k => z • y.val)
            ((map_smul f (s j) x.val).symm.trans (congrArg f hx.2.symm))
        _ = _ :=
          (vdBSplitCYTraceCornerContract_tmul LX RX LY RY i j y x (f.comp (RX s))).symm
    · calc
        _ = f x.val • RY s y.val := by rw [vdBSplitCYTraceCornerContract_tmul, map_smul]
        _ = f x.val • (s i • y.val) := congrArg (fun z : Y => f x.val • z) hy.2
        _ = (s i * f x.val) • y.val :=
          (smul_comm (f x.val) (s i) y.val).trans (mul_smul _ _ _).symm
        _ = f (LX s x.val) • y.val :=
          congrArg (fun z : k => z • y.val)
            ((map_smul f (s i) x.val).symm.trans (congrArg f hx.1.symm))
        _ = _ :=
          (vdBSplitCYTraceCornerContract_tmul LX RX LY RY i j y x (f.comp (LX s))).symm
  | add v w hv hw =>
    exact ⟨by simp only [map_add, LinearMap.add_apply, hv.1, hw.1],
      by simp only [map_add, LinearMap.add_apply, hv.2, hw.2]⟩

variable [Fintype I]
  (t : ∀ i j : I, VdBActualReverseCorners LY RY i j ⊗[k] VdBActualForwardCorners LX RX i j)

include commX commY in
theorem vdBSplitCYTraceContract_dual (s : I → k) (f : X →ₗ[k] k) :
    LY s (vdBSplitCYTraceContract LX RX LY RY t f) =
      vdBSplitCYTraceContract LX RX LY RY t (f.comp (RX s)) ∧
    RY s (vdBSplitCYTraceContract LX RX LY RY t f) =
      vdBSplitCYTraceContract LX RX LY RY t (f.comp (LX s)) := by
  simp only [vdBSplitCYTraceContract_read, map_sum]
  exact ⟨Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ =>
      (vdBSplitCYTraceCornerContract_dual LX RX LY RY commX commY i j (t i j) s f).1),
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ =>
      (vdBSplitCYTraceCornerContract_dual LX RX LY RY commX commY i j (t i j) s f).2)⟩

def vdBSplitCYTraceEta (nd : Function.Bijective (vdBSplitCYTraceContract LX RX LY RY t)) :
    Y ≃ₗ[k] (X →ₗ[k] k) :=
  (LinearEquiv.ofBijective (vdBSplitCYTraceContract LX RX LY RY t) nd).symm

include commX commY in
theorem vdBSplitCYTraceEta_dual (nd : Function.Bijective (vdBSplitCYTraceContract LX RX LY RY t))
    (s : I → k) (y : Y) (x : X) :
    vdBSplitCYTraceEta LX RX LY RY t nd (LY s y) x =
      vdBSplitCYTraceEta LX RX LY RY t nd y (RX s x) ∧
    vdBSplitCYTraceEta LX RX LY RY t nd (RY s y) x =
      vdBSplitCYTraceEta LX RX LY RY t nd y (LX s x) := by
  let C : (X →ₗ[k] k) →ₗ[k] Y := vdBSplitCYTraceContract LX RX LY RY t
  let E : (X →ₗ[k] k) ≃ₗ[k] Y := LinearEquiv.ofBijective C nd
  have hy : C (E.symm y) = y := E.apply_symm_apply y
  have hd := vdBSplitCYTraceContract_dual LX RX LY RY commX commY t s (E.symm y)
  have hL : E.symm (LY s y) = (E.symm y).comp (RX s) := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (LY s) hy.symm).trans hd.1
  have hR : E.symm (RY s y) = (E.symm y).comp (LX s) := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (RY s) hy.symm).trans hd.2
  change E.symm (LY s y) x = E.symm y (RX s x) ∧
    E.symm (RY s y) x = E.symm y (LX s x)
  exact ⟨congrArg (fun f : X →ₗ[k] k => f x) hL, congrArg (fun f : X →ₗ[k] k => f x) hR⟩

#print axioms vdBSplitCYTraceCornerContract_dual
#print axioms vdBSplitCYTraceContract_dual
#print axioms vdBSplitCYTraceEta_dual
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
