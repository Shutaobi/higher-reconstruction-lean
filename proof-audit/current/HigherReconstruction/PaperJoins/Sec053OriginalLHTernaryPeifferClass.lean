import HigherReconstruction.PaperJoins.Sec053OriginalLHOddTernaryPhysicalRow
import HigherReconstruction.PaperJoins.Sec053OriginalLHPhysicalEvenSourceRows
import HigherReconstruction.PaperJoins.Sec053OriginalLHEvenSourceBinaryAll
import HigherReconstruction.PaperJoins.Sec053OriginalLHPeifferChoice
import HigherReconstruction.PaperJoins.Sec053OriginalFirstTernaryNormalizedCochain
import HigherReconstruction.PeifferBarQuasi

/-! The cycle here is the actual selected minimal ternary itself. The four-term
calculation uses the original chain-valued second Taylor coefficient, never its
cohomology class, and never postulates a comparison between Hochschild cycles. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
open BarTriangular BarVariation HHBarMap HHPrimitive PeifferLinear PeifferBridge TwoTerm
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (F : Anchor.Local.Fibre (originalPeifferCoordinates51 W))

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6500 in
/-- The ordinary signed ternary in the original odd kernel is minus the
Peiffer obstruction of the section and defect lift read from that same F. -/
theorem originalLHFirstTernary_gamma53 (a b c : W.words.fragment.H0) :
    let E := (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
      (originalPeifferZeroCoordinates51 W F)).symm
    let U := originalLHPeifferChoice53 W F
    (originalLHFirstOddTernary53 W F (E a) (E b) (E c)).val =
      -gamma (balanced W).act U.σ (fun x y => U.v x y) a b c := by
  let E := (LinearEquiv.ofBijective (originalPeifferMinimal51 W F).zeroCoordinates
    (originalPeifferZeroCoordinates51 W F)).symm
  let e := originalLHEvenSource53 W F
  let l := letter.comp e
  let T := taylor F.m
  let Y := T (l a * l b * l c)
  let R := originalLHPhysicalRows53 W F
  let t := originalLHFirstOddTernary53 W F (E a) (E b) (E c)
  let v := originalLHOrdinaryTwo53 W F
  let s := originalLHSigma53 W F
  let X := balanced W
  have chain : R (letter Y) + R (letter (T (l a * l b)) * l c) -
      R (l a * letter (T (l b * l c))) =
      -(R (l a) * R (l b * l c)) + R (l a * l b) * R (l c) := by
    have k3 := congrArg (originalPhysicalWindowInverse53 W).alg
      (originalLHThreeEvenWindowVectors53 W F (E a) (E b) (E c))
    simpa only [map_add, map_sub, map_neg, map_mul] using k3
  have ab : T (l a * l b) = -e (a*b) := originalLHEvenSource_binary_all53 W F a b
  have bc : T (l b * l c) = -e (b*c) := originalLHEvenSource_binary_all53 W F b c
  rw [ab,bc] at chain
  simp only [map_neg,neg_mul,mul_neg] at chain
  have paired := congrArg (unwrap X) chain
  have one (x : W.words.fragment.H0) : unwrap X (R (l x)) = (s x,0) :=
    originalLHPhysicalEvenSourceOne53 W F x
  have two (x y : W.words.fragment.H0) : unwrap X (R (l x * l y)) = (0,-v x y) :=
    originalLHPhysicalEvenSourcePair53 W F x y
  have odd : unwrap X (R (letter Y)) = (0,-t.val) :=
    originalLHOddTernaryPhysicalRow53 W F a b c
  change unwrap X (R (letter Y) + -R (l (a*b) * l c) - -R (l a * l (b*c))) =
    unwrap X (-(R (l a) * R (l b * l c)) + R (l a * l b) * R (l c)) at paired
  have leftval : (unwrap X (R (l a) * R (l b * l c))).2 = -(X.act.L (s a) (v b c)) := by
    change (μ X (unwrap X (R (l a))) (unwrap X (R (l b * l c)))).2 = _
    rw [one a, two b c, μ_apply]
    simp
  have rightval : (unwrap X (R (l a * l b) * R (l c))).2 = -(X.act.R (s c) (v a b)) := by
    change (μ X (unwrap X (R (l a * l b))) (unwrap X (R (l c)))).2 = _
    rw [two a b, one c, μ_apply]
    simp
  simp only [map_add,map_sub,map_neg,odd,two] at paired
  have scalar := congrArg Prod.snd paired
  simp only [Prod.snd_add, Prod.snd_sub, Prod.snd_neg, neg_neg] at scalar
  rw [leftval,rightval] at scalar
  have raw : -t.val + v (a*b) c - v a (b*c) =
      X.act.L (s a) (v b c) - X.act.R (s c) (v a b) := by
    simpa only [neg_neg, sub_eq_add_neg] using scalar
  change t.val = -(X.act.L (s a) (v b c) - v (a*b) c + v a (b*c) - X.act.R (s c) (v a b))
  calc
    _ = -(-t.val + v (a*b) c - v a (b*c)) + v (a*b) c - v a (b*c) := by abel
    _ = _ := by rw [raw]; abel

variable {C Ω : Type u} [CommRing C] [AddCommGroup Ω] [Module k Ω] [Module C Ω]
  [SMulCommClass C k Ω] {s : (balanced W).Choice}
  {A : FixedPhi.Actions k C W.words.fragment.H0 Ω}
  (p : Coefficients (balanced W) s A)

/-- Agreement in the actual coefficient module, at every ordered triple. -/
theorem originalLHTernary_eq_own_cocycle53 (a b c : W.words.fragment.H0) :
    originalLHFirstTernaryCochain53 W F p a b c = -(p.cycle (originalLHPeifferChoice53 W F)).val a b c := by
  rw [originalLHFirstTernaryCochain_apply53, p.cycle_formula, ← map_neg]
  apply congrArg p.e
  apply Subtype.ext
  exact originalLHFirstTernary_gamma53 W F a b c

/-- Closedness proved from the pointwise calculation; its value is literally the
given first ternary, rather than an equivalent chosen cochain by definition. -/
def originalLHActualTernaryCycle53 : A.cycles := by
  let f := fun x y z => originalLHFirstTernaryCochain53 W F p x y z
  refine ⟨f, ?_⟩
  have e : f = (-(p.cycle (originalLHPeifferChoice53 W F))).val := by
    funext x y z
    exact originalLHTernary_eq_own_cocycle53 W F p x y z
  rw [e]
  exact (-(p.cycle (originalLHPeifferChoice53 W F))).property

theorem originalLHActualTernaryClass53 (u : (balanced W).Choice) :
    A.kappa (originalLHActualTernaryCycle53 W F p) = -A.kappa (p.cycle u) := by
  have e : originalLHActualTernaryCycle53 W F p =
      TwoTerm.minimal p (originalLHPeifferChoice53 W F) := by
    apply Subtype.ext
    funext x y z
    exact originalLHTernary_eq_own_cocycle53 W F p x y z
  exact (congrArg A.kappa e).trans (PeifferBar.signed_kappa p (originalLHPeifferChoice53 W F) u)

#print axioms originalLHFirstTernary_gamma53
#print axioms originalLHTernary_eq_own_cocycle53
#print axioms originalLHActualTernaryClass53
end HigherReconstruction.PeifferBar.Adjoined.MinimalIngress
end