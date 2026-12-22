import HigherReconstruction.HHBarCharPrismPrincipalJetSameArrowCone31
import HigherReconstruction.HHBarCharPolyQuasiLiteralJetCone31

/-! Apply the strictly verified original cone acyclicity to the cone of
the actual descended M.includeP, in each original ordered Bool pair. -/
noncomputable section
namespace HigherReconstruction.DiagonalTriangle
open DiagonalTower
universe u v
variable {R : Type u} [CommRing R] {D E : Cochain.{u,v} R}

theorem quasi_of_mappingCone_exact31 (f : Chain D E)
    (h : ∀ (n : ℤ) (z : (mappingCone f).X (n + 1)),
      (mappingCone f).d (n + 1) z = 0 → ∃ a : (mappingCone f).X n, (mappingCone f).d n a = z) :
    Quasi f := by
  constructor
  · intro n y hy
    have hz : (mappingCone f).d (n + 1) (y, 0) = 0 := by
      apply Prod.ext
      · change E.d (n + 1) y + f.app (n + 1 + 1) 0 = 0
        rw [hy, map_zero, zero_add]
      · change -D.d (n + 1 + 1) 0 = 0
        rw [map_zero, neg_zero]
    obtain ⟨⟨w, x⟩, e⟩ := h n (y, 0) hz
    have hx : D.d (n + 1) x = 0 :=
      neg_eq_zero.mp (congrArg (fun a : (mappingCone f).X (n + 1) => a.2) e)
    have hw : E.d n w + f.app (n + 1) x = y :=
      congrArg (fun a : (mappingCone f).X (n + 1) => a.1) e
    exact ⟨x, hx, w, (add_comm _ _).trans hw⟩
  · intro n
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
    rintro x hx ⟨w, hw⟩
    have hz : (mappingCone f).d (m + 1) (-w, x) = 0 := by
      apply Prod.ext
      · change E.d (m + 1) (-w) + f.app (m + 1 + 1) x = 0
        rw [map_neg, hw, neg_add_cancel]
      · change -D.d (m + 1 + 1) x = 0
        rw [hx, neg_zero]
    obtain ⟨a, e⟩ := h m (-w, x) hz
    refine ⟨-a.2, ?_⟩
    rw [map_neg]
    exact congrArg (fun z : (mappingCone f).X (m + 1) => z.2) e

#print axioms quasi_of_mappingCone_exact31
end HigherReconstruction.DiagonalTriangle

namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalTriangle
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

def literalPolyJetIncludeP31 (M : Omission T b) (i j : Bool) (N : ℕ) :
    Chain (principalScalarJetCochain31 (M.reducedP i j) (_root_.Polynomial.X ^ N))
      (principalScalarJetCochain31 (M.fullP i j) (_root_.Polynomial.X ^ N)) :=
  principalScalarJetChain31 (M.includeP i j) (_root_.Polynomial.X ^ N)

theorem literalPolyJetIncludeP_app_mk31 (M : Omission T b) (i j : Bool) (N : ℕ)
    (n : ℤ) (x : (M.reducedP i j).X n) :
    (M.literalPolyJetIncludeP31 i j N).app n
      (principalScalarReduction31 (M.reducedP i j) (_root_.Polynomial.X ^ N) n x) =
    principalScalarReduction31 (M.fullP i j) (_root_.Polynomial.X ^ N) n ((M.includeP i j).app n x) :=
  principalScalarJetChain_app_mk31 (M.includeP i j) (_root_.Polynomial.X ^ N) n x

theorem literalPolyJetIncludeP_sameCone_exact31 (M : Omission T b) (i j : Bool) (N : ℕ)
    (n : ℤ) (z : (mappingCone (M.literalPolyJetIncludeP31 i j N)).X (n + 1))
    (hz : (mappingCone (M.literalPolyJetIncludeP31 i j N)).d (n + 1) z = 0) :
    ∃ a : (mappingCone (M.literalPolyJetIncludeP31 i j N)).X n,
      (mappingCone (M.literalPolyJetIncludeP31 i j N)).d n a = z := by
  let f := M.includeP i j
  let r : _root_.Polynomial k := _root_.Polynomial.X ^ N
  let e := principalScalarJetSameCone31 f r
  let e' := principalScalarJetSameConeInv31 f r
  let z₀ : (M.originalPolyIncludeConeLiteralJet31 i j N).X (n + 1) := e'.app (n + 1) z
  have hz' : (mappingCone (principalScalarJetChain31 f r)).d (n + 1) z = 0 := hz
  have hz₀ : (M.originalPolyIncludeConeLiteralJet31 i j N).d (n + 1) z₀ = 0 := by
    change (principalScalarJetCochain31 (mappingCone f) r).d (n + 1) (e'.app (n + 1) z) = 0
    rw [e'.comm, hz', map_zero]
  obtain ⟨a, ha⟩ := M.includeP_literalJet_cone_exact31 i j N n z₀ hz₀
  have ha' : (principalScalarJetCochain31 (mappingCone f) r).d n a = e'.app (n + 1) z := ha
  refine ⟨e.app n a, ?_⟩
  change (mappingCone (principalScalarJetChain31 f r)).d n (e.app n a) = z
  rw [e.comm, ha']
  exact principalScalarJetSameCone_hom_inv31 f r (n + 1) z

theorem literalPolyJetIncludeP_quasi31 (M : Omission T b) (i j : Bool) (N : ℕ) :
    Quasi (M.literalPolyJetIncludeP31 i j N) :=
  quasi_of_mappingCone_exact31 _ (M.literalPolyJetIncludeP_sameCone_exact31 i j N)

#print axioms literalPolyJetIncludeP_app_mk31
#print axioms literalPolyJetIncludeP_sameCone_exact31
#print axioms literalPolyJetIncludeP_quasi31
end HigherReconstruction.Characteristic.K.Axis.Omission
