import HigherReconstruction.PaperJoins.Sec043OriginalZeroUnitContraction

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.HHBarMap HigherReconstruction.HHBarMap.DGSide

universe u
variable {k : Type u} [Field k]

/-- The ordinary marking transports vanishing. No second vanishing hypothesis. -/
theorem originalZeroAcross (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) : Subsingleton (H Y.D 0) := by
  constructor
  intro a b
  apply (baseLabel_bijective Y).injective
  apply θ.symm.injective
  exact (originalGoodZeroCarrier X hx).elim _ _

private def zeroMarkedStrict (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hz : Subsingleton (Y.Trunc 0)) :
    StrictDG (X.good 0).W (X.good 0).d (Y.good 0).W (Y.good 0).d where
  alg := θ.toAlgHom
  grade := by
    intro j x _
    change θ x ∈ Y.truncW 0 j
    rw [hz.elim (θ x) 0]
    exact (Y.truncW 0 j).zero_mem
  chain _ := hz.elim _ _

/-- The middle edge is the marked ordinary algebra isomorphism itself. It has a
strict inverse on the two actual good-zero quotient algebras. -/
def originalZeroMiddle (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) : Edge (X.good 0) (Y.good 0) := by
  let hp := originalGoodZeroCarrier X hx
  let hq := originalGoodZeroCarrier Y (originalZeroAcross X Y θ hx)
  let F := zeroMarkedStrict X Y θ hq
  let G := zeroMarkedStrict Y X θ.symm hp
  have gf : F.thenMap G = StrictDG.ident (X.good 0).W (X.good 0).d :=
    StrictDG.ext (fun x => θ.symm_apply_apply x)
  have fg : G.thenMap F = StrictDG.ident (Y.good 0).W (Y.good 0).d :=
    StrictDG.ext (fun y => θ.apply_symm_apply y)
  refine ⟨F, ?_⟩
  intro j
  constructor
  · have q : Function.LeftInverse (G.onH j) (F.onH j) := by
      intro x
      rw [← StrictDG.thenMap_H, gf, StrictDG.ident_H]
    exact q.injective
  · have q : Function.RightInverse (G.onH j) (F.onH j) := by
      intro y
      rw [← StrictDG.thenMap_H, fg, StrictDG.ident_H]
    exact q.surjective

theorem originalZeroMiddle_label (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) :
    (originalZeroMiddle X Y θ hx).f.alg = θ.toAlgHom := rfl

/-- X → X.good(0) → Y.good(0) ← Y. Neither acyclic total algebra is
identified with zero and no strictly unital map 0 → X or 0 → Y is used. -/
def originalZeroZigzag (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) : Zigzag X.D Y.D :=
  (((Zigzag.nil X.D).fwd (originalGoodZeroEdge X hx)).fwd
    (originalZeroMiddle X Y θ hx)).bwd (originalGoodZeroEdge Y (originalZeroAcross X Y θ hx))

theorem originalZeroZigzag_mark (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hx : Subsingleton (H X.D 0)) (x : H X.D 0) :
    baseLabel Y ((originalZeroZigzag X Y θ hx).equiv 0 x) = θ (baseLabel X x) :=
  (originalGoodZeroCarrier Y (originalZeroAcross X Y θ hx)).elim _ _

/-- Vacuity is at the level of labels in the original right-module matrix:
there is not even one simple unital right module over this ordinary algebra. -/
theorem originalZeroNoSimpleRight (X : Negative k) (hx : Subsingleton (H X.D 0))
    (S : Type u) [AddCommGroup S] [Module (X.Trunc 0)ᵐᵒᵖ S] :
    ¬ IsSimpleModule (X.Trunc 0)ᵐᵒᵖ S := by
  intro hs
  letI : IsSimpleModule (X.Trunc 0)ᵐᵒᵖ S := hs
  have h10 : (1 : (X.Trunc 0)ᵐᵒᵖ) = 0 :=
    congrArg MulOpposite.op ((originalGoodZeroCarrier X hx).elim 1 0)
  have kill (s : S) : s = 0 := calc
    s = (1 : (X.Trunc 0)ᵐᵒᵖ) • s := (one_smul _ _).symm
    _ = (0 : (X.Trunc 0)ᵐᵒᵖ) • s := congrArg (fun c : (X.Trunc 0)ᵐᵒᵖ => c • s) h10
    _ = 0 := zero_smul _ _
  obtain ⟨a,b,ne⟩ := (IsSimpleModule.nontrivial (X.Trunc 0)ᵐᵒᵖ S).exists_pair_ne
  exact ne ((kill a).trans (kill b).symm)

#print axioms originalZeroMiddle_label
#print axioms originalZeroZigzag
#print axioms originalZeroZigzag_mark
#print axioms originalZeroNoSimpleRight
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end
