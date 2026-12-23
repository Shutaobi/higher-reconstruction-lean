import HigherReconstruction.PaperJoins.Sec043OriginalAllFixedPostnikovBranches
import HigherReconstruction.PaperJoins.Sec043SameMinimalSourceCOS35Envelope

/-! Common matrix, full bimodule, and ordinary marked dg conclusions.
The only strictification premise here is the *documented* adjunction and
quasi-isomorphic unit for the one selected source. In particular it is
not an assertion that this f, or any f agreeing on H⁰, extends. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide
universe u
variable {k : Type u} [Field k]

/-- The raw input from COS, Rmk. 3.3/Prop. 3.5 for E, including the
defining restriction-along-the-unit formula on all Taylor words. -/
def originalCOS35At43 {I R : Type u} [Ring R] [Algebra k R] (E : Model k I R)
    (m : ∀ a, E.m [a] = 0) : Prop :=
  ∃ (U : AlgebraDG k) (rho : {p : Words k I →ₗ[k] U.T // Taylor E U.W U.d p})
    (adj : ∀ Y : AlgebraDG k, StrictDG U.W U.d Y.W Y.d ≃
      {p : Words k I →ₗ[k] Y.T // Taylor E Y.W Y.d p}),
    (∀ (Y : AlgebraDG k) (g : StrictDG U.W U.d Y.W Y.d) (w : List I),
      (adj Y g).val (word w) = g.alg (rho.val (word w))) ∧
    (∀ q : ℤ, Function.Bijective (classes rho.property m q))

private theorem liveRightCoefficient43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (h : Nontrivial (X.Trunc 0)) : Nontrivial (Y.Trunc 0) := by
  obtain ⟨⟨a,b,ha⟩⟩ := h
  exact ⟨⟨θ a,θ b,fun hab => ha (θ.injective hab)⟩⟩

def paperCOS35ForFixed43 {X Y : Negative k} {θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0}
    {d : ℤ} {hd : 2 ≤ d} (c : OriginalFixedCut43 X Y θ d hd) : Prop :=
  match c with
  | .acyclic _ _ => True
  | .live h P =>
    letI : Nontrivial (X.Trunc 0) := h
    letI : Nontrivial (Y.Trunc 0) := liveRightCoefficient43 X Y θ h
    letI : Nontrivial X.D.T := originalTotalNontrivial X
    letI : Nontrivial Y.D.T := originalTotalNontrivial Y
    originalCOS35At43 P.E P.m

/-- In the zero branch H^i(X) and H^i(Y) are zero modules; the
bimodule comparison works for *every* supplied original action, since
every scalar action on each of those spaces is equal. The head theorem
already constructs actions on those same spaces, so this is not a
comparison of empty collections of actions. -/
def zeroLayerActions43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (i : ℤ) : Prop :=
  ∀ (a : Module (Env k (X.Trunc 0)) (H X.D i))
    (b : Module (Env k (Y.Trunc 0)) (H Y.D i)),
    letI := a
    letI := b
    letI := restriction (env θ) (H Y.D i)
    Nonempty (H X.D i ≃ₗ[Env k (X.Trunc 0)] H Y.D i)

private theorem zeroFullLayer43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (hz : Subsingleton (H X.D 0)) (i : ℤ) : zeroLayerActions43 X Y θ i := by
  intro a b
  letI := a
  letI := b
  letI := restriction (env θ) (H Y.D i)
  have sx := originalZeroAllDegrees X hz i
  have sy := originalZeroAllDegrees Y (originalZeroAcross X Y θ hz) i
  let l : H X.D i →ₗ[Env k (X.Trunc 0)] H Y.D i := 0
  exact ⟨LinearEquiv.ofBijective l ⟨fun _ _ _ => sx.elim _ _,fun y => ⟨0,sy.elim _ y⟩⟩⟩

/-- The nonzero case is literally the two-sided action on the actual
cohomology of the input pairs; it is not an isomorphism of k-spaces. -/
def paperFullBimoduleForFixed43 {X Y : Negative k} {θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0}
    {d : ℤ} {hd : 2 ≤ d} (c : OriginalFixedCut43 X Y θ d hd) : Prop :=
  match c with
  | .acyclic _ _ => zeroLayerActions43 X Y θ (1-d)
  | .live h _ =>
    letI : Nontrivial (X.Trunc 0) := h
    letI : Nontrivial (Y.Trunc 0) := liveRightCoefficient43 X Y θ h
    letI : Nontrivial X.D.T := originalTotalNontrivial X
    letI : Nontrivial Y.D.T := originalTotalNontrivial Y
    layers θ (quotientPresents X (HomBasis.choose X.D)) (quotientPresents Y (HomBasis.choose Y.D)) (1-d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
theorem paperFixedPostnikovAndOriginalDGAll43 (X Y : Negative k)
    (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0) (d : ℤ) (hd : 2 ≤ d)
    (c : OriginalFixedCut43 X Y θ d hd)
    (hyp : (fixedReadings43 c).finiteAndAbove)
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [IsNoetherianRing Z] [Module.Finite Z (X.Trunc 0)]
    [IsLocalRing Z] [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (literature : paperCOS35ForFixed43 c) :
    let r := fixedReadings43 c
    let mx := originalPairExtMatrix43 X Y θ d
    let dg := ∃ z : Zigzag X.D Y.D, ∀ x, baseLabel Y (z.equiv 0 x) = θ (baseLabel X x)
    (r.extending ↔ mx) ∧ (mx ↔ r.head) ∧ (r.head ↔ r.extending) ∧
    (paperFullBimoduleForFixed43 c ↔ mx) ∧ (mx ↔ dg) := by
  have main := paperFixedPostnikovAllOriginalBranches43 X Y θ d hd c hyp roots Z res
  refine ⟨main.1, main.2.1, main.2.2.1, ?_, main.2.2.2 ?_⟩
  · cases c with
    | acyclic hz P =>
      exact ⟨fun _ => originalPairExtMatrix_empty43 X Y θ hz d, fun _ => zeroFullLayer43 X Y θ hz (1-d)⟩
    | live h P =>
      letI : Nontrivial (X.Trunc 0) := h
      letI : Nontrivial (Y.Trunc 0) := liveRightCoefficient43 X Y θ h
      letI : Nontrivial X.D.T := originalTotalNontrivial X
      letI : Nontrivial Y.D.T := originalTotalNontrivial Y
      obtain ⟨fx,fy,v,w⟩ := hyp
      have e := paperFixedPostnikovAndDg43 X Y P.t P.s P.m P.n P.qi P.qi' d hd
        fx fy v w roots Z res P.f P.f0 P.inv
      dsimp only at e
      rw [P.label] at e
      exact e.2.2.2.1.trans main.1
  · cases c with
    | acyclic _ _ => trivial
    | live h P =>
      letI : Nontrivial (X.Trunc 0) := h
      letI : Nontrivial (Y.Trunc 0) := liveRightCoefficient43 X Y θ h
      letI : Nontrivial X.D.T := originalTotalNontrivial X
      letI : Nontrivial Y.D.T := originalTotalNontrivial Y
      obtain ⟨U,rho,adj,mate,uq⟩ := literature
      exact hasEnvelope_of_COS35_sameModel43 P.E P.m U rho adj mate uq

#print axioms paperFixedPostnikovAndOriginalDGAll43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end