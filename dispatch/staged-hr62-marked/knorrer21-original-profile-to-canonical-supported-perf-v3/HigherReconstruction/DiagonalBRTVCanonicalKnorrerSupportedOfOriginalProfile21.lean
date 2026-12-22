import HigherReconstruction.DiagonalBRTVActualCanonicalKnorrerSupportedPerf21
import HigherReconstruction.DiagonalSelectedTwOriginal
import HigherReconstruction.PeifferKnorrerStable

/-! The original stable ring isomorphism from the supplied profile
is the very isomorphism of the fixed padded quotient used by the
canonical Knörrer support comparison. Use the two given canonical
models and their prescribed perfect presentations; no residue map is
added to the argument. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation

open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Characteristic.K.HExt.Polar BRTV BRTV.Hyperbolic BRTV.SYStalk.OmegaCup31

/- Split.quotient_local and OriginalProfile are on the frozen
    Type-level coordinates. Read locality at abstract F and n first,
    before specializing to the two equation-dependent padding counts. -/
 private theorem originalProfilePadLocal21
     {k I : Type} [Field k] [Fintype I] [DecidableEq I]
     (q : _root_.HigherReconstruction.FormalDiagonalHessian.P k I) (hq : q ∈ IsLocalRing.maximalIdeal (_root_.HigherReconstruction.FormalDiagonalHessian.P k I)^2) (n : ℕ) :
     IsLocalRing (rings q n) := by
   have hs : iterate q n ∈ IsLocalRing.maximalIdeal (_root_.HigherReconstruction.FormalDiagonalHessian.P k (BRTV.Hyperbolic.Extra I n))^2 :=
     iterate_sq (F:=q) hq n
   exact Split.quotient_local (iterate q n) hs
 
 variable {k I J R S : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S]
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=S)

theorem canonicalSupportedPerf_of_originalProfile21
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (roots : HHPrimitive.Block.RootCondition k) (h : E.OriginalProfile F M)
    (pL : Fibre.ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv E.coords))
    (pR : Fibre.ConstructedProjectiveQuartetInputs31 (Fibre.ofEquiv F.coords))
    (orderL : LiteralStandardTakahashiPublished21 k (Fibre.ofEquiv E.coords))
    (orderR : LiteralStandardTakahashiPublished21 k (Fibre.ofEquiv F.coords))
    (padL :
      letI : IsLocalRing (rings E.F (E.padLeft F M)) :=
        originalProfilePadLocal21 E.F E.sing (E.padLeft F M)
      Fibre.ConstructedProjectiveQuartetInputs31
        (Fibre.ofEquiv (F := iterate E.F (E.padLeft F M))
          (AlgEquiv.refl : rings E.F (E.padLeft F M) ≃ₐ[k] rings E.F (E.padLeft F M))))
    (padR :
      letI : IsLocalRing (rings E.F (E.padLeft F M)) :=
        originalProfilePadLocal21 E.F E.sing (E.padLeft F M)
      ∀ e : rings E.F (E.padLeft F M) ≃ₐ[k] rings F.F (E.padRight F M),
        Fibre.ConstructedProjectiveQuartetInputs31
          (Fibre.ofEquiv (F := iterate F.F (E.padRight F M)) e))
    (period : Periodicity k)
    (P : PerfModel (S₀).model) (Q : PerfModel (T₀).model)
    (P₀ : PerfModel (S₀).supported) (P₁ : PerfModel (T₀).supported) :
    ∃ q : OnPerfect (S₀).supported (T₀).supported, q.left = P₀ ∧ q.right = P₁ := by
  have odd := ((E.split M).parity_iff (F.split M)).mp h.2
  obtain ⟨_,⟨e⟩⟩ := E.original_stable F M roots odd h.1
  letI : IsLocalRing (rings E.F (E.padLeft F M)) :=
    originalProfilePadLocal21 E.F E.sing (E.padLeft F M)
  obtain ⟨bL,hbL⟩ := exists_splitting E.F
    ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) E.sing))
  obtain ⟨bR,hbR⟩ := exists_splitting F.F
    ((Fibre.max_iff _).mp (Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0) F.sing))
  exact Fibre.actualCanonicalKnorrerSupportedPerf21
    (m := E.padLeft F M) (n := E.padRight F M)
    (Fibre.ofEquiv E.coords) (Fibre.ofEquiv F.coords) (BRTV.affine E.nz) (BRTV.affine F.nz)
    pL pR E.nz F.nz E.sing F.sing hbL hbR orderL orderR e padL (padR e) period P Q P₀ P₁

#print axioms canonicalSupportedPerf_of_originalProfile21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
