import HigherReconstruction.DiagonalNormalJoint
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Graded
variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

open Components
variable {Q : Pieces k A} {M : Bimodule P X} {N : Bimodule P Y}
    {U : Bimodule Q X} {V : Bimodule Q Y} {f : X →ₗ[k] Y}

/-- Cut the second graded Hom at a fixed change, on the unrestricted
algebraic Hom. The input decomposition has finite support for each
individual vector; there is no finiteness assumption on the map. -/
def clip (U : Bimodule Q X) (V : Bimodule Q Y) (l : ℤ) (f : X →ₗ[k] Y) :
    X →ₗ[k] Y :=
  (DirectSum.toModule k ℤ Y fun r =>
    ((extract V.direct (l+r)).comp f).comp (U.G r).subtype).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap U.G) U.direct).symm.toLinearMap

theorem clip_at (U : Bimodule Q X) (V : Bimodule Q Y) (l : ℤ) (f : X →ₗ[k] Y)
    {x : X} (hx : x ∈ U.G r) :
    clip U V l f x = extract V.direct (l+r) (f x) := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap U.G) U.direct
  let z : U.G r := ⟨x,hx⟩
  let w := DirectSum.lof k ℤ (fun i => U.G i) r z
  have e : s w = x := DirectSum.coeLinearMap_of U.G r z
  change DirectSum.toModule k ℤ Y _ (s.symm x) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  rfl

theorem clip_fixed {l : ℤ} (h : ∀ ⦃r x⦄, x ∈ U.G r → f x ∈ V.G (l+r)) :
    clip U V l f = f := by
  apply LinearMap.ext
  intro x
  refine U.all (fun t => clip U V l f t = f t) x ?_ ?_ ?_
  · intro p a ha;rw [clip_at U V l f ha,extract_at V.direct _ (h ha),if_pos rfl]
  · simp
  · intro a b ha hb;rw [map_add,ha,hb,map_add]

theorem clip_pure (V : Bimodule Q Y) (l : ℤ) (f : X →ₗ[k] Y)
    {x : X} (hx : x ∈ U.G r) :
    clip U V l f x ∈ V.G (l+r) := by
  rw [clip_at _ _ _ _ hx];exact extract_mem V.direct _ _

/-- Same underlying actions and simultaneous homogeneous spans, with
no compatibility required between the two grading labels. -/
structure Parallel (M : Bimodule P X) (U : Bimodule Q X) : Prop where
  joint : Joint M.G U.G
  left : M.L = U.L
  right : M.R = U.R

theorem EMap.clip_left (hf : EMap M N d f) (a : Joint P.G Q.G)
    (h : Parallel M U) (g : Parallel N V) (l : ℤ) {b : A} (hb : b ∈ P.G r) (x : X) :
    clip U V l f (M.L b x) = parity k (d*r) • N.L b (clip U V l f x) := by
  refine a.all hb (fun b => clip U V l f (M.L b x) =
    parity k (d*r) • N.L b (clip U V l f x)) ?_ ?_ ?_
  · intro q c hc hc'
    refine U.all (fun t => clip U V l f (M.L c t) =
      parity k (d*r) • N.L c (clip U V l f t)) x ?_ ?_ ?_
    · intro p v hv
      have hcv : M.L c v ∈ U.G (q+p) := h.left.symm ▸ U.memL hc' hv
      have H : ∀ {i y}, y ∈ V.G i → N.L c y ∈ V.G (q+i) := by
        intro i y hy;rw [g.left];exact V.memL hc' hy
      rw [clip_at U V l f hcv,hf.left hc,map_smul,clip_at U V l f hv,
        show l+(q+p) = q+(l+p) by omega,through V.direct V.direct (N.L c) q H]
    · simp
    · intro u v hu hv;rw [map_add,map_add,hu,hv,map_add,map_add,smul_add]
  · simp
  · intro u v hu hv
    rw [map_add,LinearMap.add_apply,map_add,hu,hv,map_add,LinearMap.add_apply,smul_add]

theorem EMap.clip_right (hf : EMap M N d f) (h : Parallel M U) (g : Parallel N V)
    (l : ℤ) (b : A) (x : X) :
    clip U V l f (M.R b x) = N.R b (clip U V l f x) := by
  refine Q.all (fun b => clip U V l f (M.R b x) = N.R b (clip U V l f x)) b ?_ ?_ ?_
  · intro q c hc
    refine U.all (fun t => clip U V l f (M.R c t) = N.R c (clip U V l f t)) x ?_ ?_ ?_
    · intro p v hv
      have hcv : M.R c v ∈ U.G (p+q) := by rw [h.right];exact U.memR hc hv
      have H : ∀ {i y}, y ∈ V.G i → N.R c y ∈ V.G (q+i) := by
        intro i y hy;rw [g.right,add_comm q];exact V.memR hc hy
      rw [clip_at U V l f hcv,hf.right,clip_at U V l f hv,
        show l+(p+q) = q+(l+p) by omega,through V.direct V.direct (N.R c) q H]
    · simp
    · intro u v hu hv;rw [map_add,map_add,hu,hv,map_add,map_add]
  · simp
  · intro u v hu hv
    rw [map_add,LinearMap.add_apply,map_add,hu,hv,map_add,LinearMap.add_apply]

theorem EMap.clipped (hf : EMap M N d f) (a : Joint P.G Q.G)
    (h : Parallel M U) (g : Parallel N V) (l : ℤ) : EMap M N d (clip U V l f) := by
  refine ⟨?_,fun hb x => hf.clip_left a h g l hb x,hf.clip_right h g l⟩
  intro p x hx
  refine h.joint.all hx (fun z => clip U V l f z ∈ N.G (d+p)) ?_ ?_ ?_
  · intro q z hz gz;rw [clip_at U V l f gz];exact g.joint.extract_mem (hf.deg hz) V.direct _
  · simp
  · intro u v hu hv;rw [map_add];exact Submodule.add_mem _ hu hv

#print axioms clip_fixed
#print axioms clip_pure
#print axioms EMap.clipped
end Graded
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
