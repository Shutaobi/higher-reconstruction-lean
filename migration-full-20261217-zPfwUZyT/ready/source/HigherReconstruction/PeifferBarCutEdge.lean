import HigherReconstruction.PeifferBarEdges
import HigherReconstruction.HHCOSRelabel

/-! # The balanced-word isomorphism as an actual labelled quasi-isomorphism -/
noncomputable section
namespace HigherReconstruction.PeifferBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J : Type u} [Field k]


open HHPrimitive PeifferLinear PeifferBridge TwoTerm
namespace Adjoined
variable {Λ Γ : Type u} [Ring Λ] [Ring Γ] [Algebra k Λ] [Algebra k Γ]
  (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]

def cutKernel : LinearMap.ker (balanced W).bd ≃ₗ[k] LinearMap.ker (cut W).bd :=
  LinearEquiv.ofBijective W.fromWords.strict.onKernel
    (W.fromWords.kernel_bijective W.cutHminus.bijective)

omit [Nontrivial W.words.fragment.H0] in
theorem cutKernel_apply (u : LinearMap.ker (balanced W).bd) :
    (cutKernel W u).val = W.cutBalanced u.val := rfl

omit [Nontrivial W.words.fragment.H0] in
theorem cutKernel_natural (z : W.words.fragment.Hminus) :
    cutKernel W (W.words.fragment.identify z) =
      W.cutModel.fragment.identify (W.cutHminus z) := (W.fromWords.natural z).symm

abbrev wordsDG := COS.side (Kernel.algebra (balanced W))
abbrev cutDG := COS.side (cutSide W)

def cutEdge : COS.Edge (wordsDG W) (cutDG W) :=
  letI := cut_nontrivial W
  Edges.edge W.fromWords.strict (φ:=W.cutH0) (fun _ => rfl) (cutKernel W).bijective

theorem cutEdge_alg (z : Total (balanced W)) :
    (cutEdge W).f.alg z = algebraEquiv W z := rfl

theorem cutEdge_zero (z : COS.H (wordsDG W) 0) :
    COS.project (cutSide W) ((cutEdge W).equiv 0 z) =
      W.cutH0 (COS.project (Kernel.algebra (balanced W)) z) :=
  Edges.projected W.fromWords.strict (Kernel.original (balanced W)) (cutChart W)
    (φ:=W.cutH0) (fun _ => rfl) z

def cutClass (m : LinearMap.ker (cut W).bd) : COS.H (cutDG W) ((-2:ℤ)+1) :=
  letI := cut_nontrivial W
  Edges.kernelClass (cut W) m

theorem cutClass_bij : Function.Bijective (cutClass W) :=
  letI := cut_nontrivial W
  Edges.kernel_bij (cut W)

theorem cutEdge_odd (m : LinearMap.ker (balanced W).bd) :
    (cutEdge W).equiv ((-2:ℤ)+1) (Edges.kernelClass (balanced W) m) =
      cutClass W (cutKernel W m) :=
  letI := cut_nontrivial W
  Edges.mapped W.fromWords.strict m

variable (Z : HAdjoin.Data k Γ) [Nontrivial Z.words.fragment.H0]
  (φ : W.words.fragment.H0 ≃ₐ[k] Z.words.fragment.H0)

def cutLabel : W.cutModel.fragment.H0 ≃ₐ[k] Z.cutModel.fragment.H0 :=
  W.cutH0.symm.trans (φ.trans Z.cutH0)

omit [Nontrivial W.words.fragment.H0] [Nontrivial Z.words.fragment.H0] in
theorem cutLabel_words (a : W.words.fragment.H0) :
    cutLabel W Z φ (W.cutH0 a) = Z.cutH0 (φ a) := by simp [cutLabel]

theorem cut_path_iff :
    COS.Over (cutLabel W Z φ) (cutSide W) (cutSide Z) ↔
    COS.Over φ (Kernel.algebra (balanced W)) (Kernel.algebra (balanced Z)) :=
  (COS.change_zero (cutEdge W) (cutEdge Z) φ W.cutH0 Z.cutH0 (cutEdge_zero W)
    (cutEdge_zero Z)).symm

def cutOdd (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd)
    (m : LinearMap.ker (cut W).bd) : LinearMap.ker (cut Z).bd := cutKernel Z (ψ ((cutKernel W).symm m))

def both (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) : Prop :=
  ∃ p : COS.Zigzag (wordsDG W) (wordsDG Z),
    (∀ h, COS.project (Kernel.algebra (balanced Z)) (p.equiv 0 h) =
      φ (COS.project (Kernel.algebra (balanced W)) h)) ∧
    ∀ m, Edges.kernelClass (balanced Z) (ψ m) =
      p.equiv ((-2:ℤ)+1) (Edges.kernelClass (balanced W) m)

def cutBoth (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) : Prop :=
  ∃ p : COS.Zigzag (cutDG W) (cutDG Z),
    (∀ h, COS.project (cutSide Z) (p.equiv 0 h) = cutLabel W Z φ (COS.project (cutSide W) h)) ∧
    ∀ m, cutClass Z (cutOdd W Z ψ m) = p.equiv ((-2:ℤ)+1) (cutClass W m)

theorem cut_both_iff (ψ : LinearMap.ker (balanced W).bd → LinearMap.ker (balanced Z).bd) :
    cutBoth W Z φ ψ ↔ both W Z φ ψ :=
  (COS.change_both (cutEdge W) (cutEdge Z) φ W.cutH0 Z.cutH0 (cutEdge_zero W) (cutEdge_zero Z)
    ψ (cutKernel W) (cutKernel Z) (cutEdge_odd W) (cutEdge_odd Z)).symm

#print axioms cutEdge
#print axioms cutKernel_natural
#print axioms cut_path_iff
#print axioms cut_both_iff
end Adjoined
end HigherReconstruction.PeifferBar

