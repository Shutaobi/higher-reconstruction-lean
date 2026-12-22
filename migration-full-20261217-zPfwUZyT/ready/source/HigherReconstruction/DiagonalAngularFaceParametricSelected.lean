import HigherReconstruction.DiagonalAngularFaceParametricProduct
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

namespace ParametricFace.RealFace
open FaceCensus
open Motion.Stokes.Configuration
variable {G : Codim b m} (F : RealFace G)

/-- Label provenance in the CF product face: interior labels in their
block order, complementary labels in their outside order, the merged
ground as none. The three ordered-ground properties tie the named
chart to the actual sector in the ambient Codim graph. -/
structure Labels where
  ia : Fin F.aerials.card ≃ ↥F.aerials
  ig : Fin F.grounds.card ≃ ↥F.grounds
  oa : Fin (b+1-F.aerials.card) ≃ {i : Fin (b+1) // i ∉ F.aerials}
  og : Fin (m-F.grounds.card+1) ≃ Option {i : Fin m // i ∉ F.grounds}
  inner_order : StrictMono (fun i => (ig i).val)
  outer_order : ∀ i j, i < j → ∀ p q, og i = some p → og j = some q → p.val < q.val
  marked : ∀ i, og i = none ↔ i.val = F.before

namespace Labels
variable {F} (L : F.Labels)

def innerArc (e : Fin F.aerials.card × (Fin F.aerials.card ⊕ Fin F.grounds.card)) : Arc b m :=
  ((L.ia e.1).val,Sum.elim (fun i => .inl (L.ia i).val) (fun i => .inr (L.ig i).val) e.2)

def outerArc
    (e : Fin (b+1-F.aerials.card) × (Fin (b+1-F.aerials.card) ⊕ Fin (m-F.grounds.card+1))) :
    Fin (b+1) × Option (Vertex b m) :=
  ((L.oa e.1).val,Sum.elim
    (fun i => some (.inl (L.oa i).val)) (fun i => (L.og i).map fun j => .inr j.val) e.2)

end Labels

variable [LinearOrder K] {F} (V : F.Local (K:=K)) (A : Analytic K k)

/-- A surviving product interpretation is tied to the selected parent
arc rows by actual lift and contraction, not just matching dimensions.
The sign is computed separately from permutation and CF face order. -/
structure Selected where
  S : Factor F.aerials.card F.grounds.card
  T : Factor (b+1-F.aerials.card) (m-F.grounds.card+1)
  L : F.Labels
  P : V.Product A S T
  inner_edge : ∀ i, (P.axes (P.permutation.symm (.inl i))).val = L.innerArc (S.edge i)
  outer_edge : ∀ i, F.contracted (P.axes (P.permutation.symm (.inr i))) = L.outerArc (T.edge i)

/-- The narrow published geometric input: only surviving product faces
of these exact selected arc rows. Degenerate faces use the local angle
restriction/degree tests and never demand product integrations. -/
def Published : Prop := F.Clean → Nonempty (Selected V A)

omit [CharZero k] in
theorem application (H : Published V A) :
    (¬ F.Clean ∧ V.value A = 0) ∨
      (F.Clean ∧ ∃ Q : Selected V A,
        V.value A =
          A.scalar (koszulSign K F.exponent * (Equiv.Perm.sign Q.P.permutation : ℤ)) *
            Q.S.weight A * Q.T.weight A) := by
  by_cases c : F.Clean
  · obtain ⟨Q⟩ := H c
    exact Or.inr ⟨c,Q,Q.P.factor⟩
  · exact Or.inl ⟨c,V.zero_of_dirty A c⟩

omit [CharZero k] in
theorem chart_application {P : Palette k I} (C : Motion.Charts K P)
    (H : Published V C.measure) :
    (¬ F.Clean ∧ V.value C.measure = 0) ∨
      (F.Clean ∧ ∃ Q : Selected V C.measure,
        V.value C.measure =
          C.measure.scalar (koszulSign K F.exponent * (Equiv.Perm.sign Q.P.permutation : ℤ)) *
            Q.S.weight C.measure * Q.T.weight C.measure) :=
  application V C.measure H

#print axioms chart_application
#print axioms application
end ParametricFace.RealFace

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

