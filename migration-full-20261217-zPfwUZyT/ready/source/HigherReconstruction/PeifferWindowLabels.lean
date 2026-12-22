import HigherReconstruction.PeifferWindowEdge
import HigherReconstruction.PeifferWindowRaw

/-! # H⁰ and H⁻¹ of the window comparison, with no free choice of labels -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]

open PeifferLinear PeifferBridge TwoTerm HHPrimitive HHBarMap.DGSide
namespace Windows
variable {R : Type u} [Ring R] [Algebra k R] (W : GoodDGCut.Model k R)
  (h : DirectSum.IsInternal W.gr.C)


variable (P : Chart k W.even W.fragment.D)

def evenCycle (a : W.even) : At.cycles (side (extn W) P).weight (side (extn W) P).dQ 0 := by
  refine ⟨(unwrap (extn W)).symm (a,0),pure_mem W P _ (by simp [InDegree]),?_⟩
  apply (unwrap (extn W)).injective
  rw [side_d,LinearEquiv.apply_symm_apply,map_zero]
  rfl

def evenClass (a : W.even) : COS.H (sourceDG W P) 0 :=
  (At.boundaries (side (extn W) P).weight (side (extn W) P).dQ 0).mkQ (evenCycle W P a)

theorem even_projected (a : W.even) :
    COS.project (side (extn W) P) (evenClass W P a) = W.fragment.q a :=
  COS.project_mk _ (evenCycle W P a)

def evenRaw : W.rawH 0 ≃ₗ[k] COS.H (first W h) 0 :=
  rawWindow W h (by decide : (-1:ℤ) ≤ 0) le_rfl

theorem even_follows (x : W.rawZ 0) :
    (edge W h P).equiv 0 (evenClass W P (W.z₀ x)) =
      evenRaw W h ((W.win.Bd 0).mkQ x) := by
  rw [evenRaw,rawWindow_mk]
  apply congrArg (At.boundaries (first W h).W (first W h).d 0).mkQ
  apply Subtype.ext
  change even W h (W.z₀ x) + odd W h 0 = _
  rw [map_zero,add_zero]
  rfl

def project : COS.H (first W h) 0 ≃ₗ[k] W.fragment.H0 :=
  (evenRaw W h).symm.trans W.h0Coord

theorem edge_zero (z : COS.H (sourceDG W P) 0) :
    project W h ((edge W h P).equiv 0 z) = COS.project (side (extn W) P) z := by
  obtain ⟨q,hq⟩ := (evenRaw W h).surjective ((edge W h P).equiv 0 z)
  obtain ⟨x,rfl⟩ := (W.win.Bd 0).mkQ_surjective q
  have eq := ((edge W h P).equiv 0).injective ((even_follows W h P x).trans hq)
  rw [← eq,even_follows,even_projected,project,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,W.h0Coord_mk]

def oddRaw : W.rawH (-1) ≃ₗ[k] COS.H (first W h) (-1) :=
  rawWindow W h (le_refl (-1)) (by decide : (-1:ℤ) ≤ 0)

def kernel : LinearMap.ker (extn W).bd ≃ₗ[k] COS.H (first W h) (-1) :=
  W.kernelCoord.symm.trans (oddRaw W h)

variable [Nontrivial W.fragment.H0]

set_option maxHeartbeats 700000 in
theorem odd_follows (x : W.rawZ (-1)) :
    (edge W h (Kernel.original (extn W))).equiv ((-2:ℤ)+1)
      (Edges.kernelClass (extn W) (W.kernelCoord ((W.win.Bd (-1)).mkQ x))) =
        oddRaw W h ((W.win.Bd (-1)).mkQ x) := by
  rw [oddRaw,rawWindow_mk]
  apply congrArg (At.boundaries (first W h).W (first W h).d (-1)).mkQ
  apply Subtype.ext
  change alg W h (Edges.representative (extn W) (W.kernelCoord ((W.win.Bd (-1)).mkQ x))).val = _
  refine (congrArg (fold W h) (Edges.representative_val (extn W) (W.kernelCoord ((W.win.Bd (-1)).mkQ x)))).trans ?_
  change even W h 0 + odd W h (W.fragment.π (W.zMinus x).val) = _
  rw [map_zero,zero_add,odd_π]
  rfl

set_option maxHeartbeats 700000 in
theorem edge_odd (m : LinearMap.ker (extn W).bd) :
    (edge W h (Kernel.original (extn W))).equiv ((-2:ℤ)+1) (Edges.kernelClass (extn W) m) =
      kernel W h m := by
  obtain ⟨q,rfl⟩ := W.kernelCoord.surjective m
  obtain ⟨x,rfl⟩ := (W.win.Bd (-1)).mkQ_surjective q
  exact (odd_follows W h x).trans
    (congrArg (oddRaw W h) (W.kernelCoord.symm_apply_apply _)).symm

#print axioms edge_zero
#print axioms edge_odd
end Windows
end HigherReconstruction.PeifferBar

