import HigherReconstruction.PaperJoins.Sec043OriginalLeftCohomRead
import HigherReconstruction.HHCOSTaggedLifting

/-! Theorem 4.3, nonzero branch. The ordinary algebra is the actual good
zero quotient on each given dg algebra. The coefficient module used below
is defined by multiplication of zero cycles, and is independent of the
chosen minimal-model witness. The proof of the three-way iff needs NO COS
envelope. Only its ordinary-dg consequence consumes the enveloping
property for the original chosen minimal source; this module does not
claim to construct that literature identification. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide
universe u
variable {k : Type u} [Field k]

def literalLeftFinite43 (X : Negative k) [Nontrivial X.D.T] : Prop :=
  ∀ (i : ℤ), i < 0 → Module.Finite (X.Trunc 0)
    ((quotientPresents X (HomBasis.choose X.D)).Graded i)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
theorem paperFixedPostnikovAndDg43 (X Y : Negative k) [Nontrivial X.D.T] [Nontrivial Y.D.T]
    {I J : Type u} {E : Model k I (X.Trunc 0)} {F : Model k J (Y.Trunc 0)}
    (t : Transition E (originalWordModel X)) (s : Transition F (originalWordModel Y))
    (m : ∀ i, E.m [i] = 0) (n : ∀ j, F.m [j] = 0)
    (qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap)))
    (qi' : Function.Bijective (Unary.onH (F.d₁_unary (originalWordModel Y) s.amap)))
    (d : ℤ) (hd : 2 ≤ d)
    (fg : literalLeftFinite43 X) (fg' : literalLeftFinite43 Y)
    (v : Intrinsic.Above (originalDGSide X) d) (v' : Intrinsic.Above (originalDGSide Y) d)
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [IsNoetherianRing Z] [Module.Finite Z (X.Trunc 0)]
    [IsLocalRing Z] [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (f : Arrow (Cut.model E m (show 1-d ≤ -1 by omega))
               (Cut.model F n (show 1-d ≤ -1 by omega)))
    (f0 : f.f [] = 0) (inv : Function.Bijective (unary f.f)) :
    let b : 1-d ≤ -1 := by omega
    let φ := stagePhi m n b f (originalCoordinates X t m qi) (originalCoordinates Y s n qi') inv
    let p := quotientPresents X (HomBasis.choose X.D)
    let q := quotientPresents Y (HomBasis.choose Y.D)
    let extending := Extension φ m n b f
    let matrix := Matches φ (originalDGSide X) (originalDGSide Y) d
    let top := heads φ p q (1-d)
    let fullLayer := layers φ p q (1-d)
    let dg := ∃ z : Zigzag X.D Y.D, ∀ x, baseLabel Y (z.equiv 0 x) = φ (baseLabel X x)
    (extending ↔ matrix) ∧ (matrix ↔ top) ∧ (top ↔ extending) ∧
    (fullLayer ↔ extending) ∧ (HasEnvelope E m → (matrix ↔ dg)) := by
  let b : 1-d ≤ -1 := by omega
  let φ := stagePhi m n b f (originalCoordinates X t m qi) (originalCoordinates Y s n qi') inv
  have core := relativePostnikov X Y t s m n qi qi' d hd
    (fun i hi => fg i hi) (fun i hi => fg' i hi) v v' roots Z res f f0 inv
  refine ⟨core.1, core.2.1, core.2.2.1, core.2.2.2, ?_⟩
  intro env
  have tags := Tagged.over (canonicalTagged X) (canonicalTagged Y) φ
  constructor
  · intro hmat
    obtain ⟨Ffull, _restricts_the_given_f⟩ := core.1.mpr hmat
    obtain ⟨span⟩ := strictify (P₁ := originalDGSide X) (P₂ := originalDGSide Y)
      t s qi qi' m n (originalCoordinates X t m qi) (originalCoordinates Y s n qi') env Ffull
    exact tags.mp span.over
  · intro z
    exact Over.matches φ t s qi qi' m n (IsLocalRing.maximalIdeal Z)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) res (tags.mpr z) d

#print axioms paperFixedPostnikovAndDg43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end