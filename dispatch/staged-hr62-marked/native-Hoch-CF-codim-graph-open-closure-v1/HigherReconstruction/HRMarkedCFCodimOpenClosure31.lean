import HigherReconstruction.HRMarkedCFExteriorAlternator31
import HigherReconstruction.HRMarkedCFOriginalEdgeJet31
import HigherReconstruction.HRMarkedCFOriginalNoPole31
import HigherReconstruction.DiagonalAngularFaceCensus

/-! The actual CF Stokes integrand on a codimension-one graph has
zero open-local exterior jet. Each graph edge jet used here is the
one attached to the literal same angle form, not a supplied closedness
or a substitute angular realization. Compactification remains separate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped BigOperators Classical
open Star.FaceCensus
universe z
variable {K : Type z} [Field K] [CharZero K] {b m : ℕ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def cfOriginalCodimLocalExterior31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m) : K :=
  ∑ i : Fin G.arcs.card, ∑ σ : Equiv.Perm (Fin (G.arcs.card+1)),
    cfExteriorRowTerm31
      (fun j ℓ => form x (v ℓ) (edges j).val.1 (edges j).val.2)
      (fun j ℓ => cfOriginalEdgeFirstJet31 x (v j) (v ℓ) (edges i).val.1 (edges i).val.2) i σ

theorem cfOriginalCodimLocalExterior_zero31 (G : Codim b m) (x : Chart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m) :
    cfOriginalCodimLocalExterior31 G x edges v = 0 := by
  unfold cfOriginalCodimLocalExterior31
  apply Finset.sum_eq_zero
  intro i _
  apply cfExteriorRow_sumZero31
  intro j ℓ
  exact sub_eq_zero.mp (cfOriginalEdgeFirstJet_closed31 x (v j) (v ℓ) (edges i).val.1 (edges i).val.2)

theorem cfOriginalCodimOpenClosed31 [LinearOrder K] [IsStrictOrderedRing K] (G : Codim b m) (x : OpenChart K b m)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin (G.arcs.card+1) → Chart K b m) :
    (∀ a : ↥G.arcs, radius (point x.val a.val.2 - aerial x.val a.val.1) ≠ 0 ∧
      radius (point x.val a.val.2 - bar (aerial x.val a.val.1)) ≠ 0) ∧
    cfOriginalCodimLocalExterior31 G x.val edges v = 0 :=
  ⟨fun a => ⟨cfOriginalDirectRadius_ne31 x a.val.1 a.val.2 (G.proper a.val a.property),
    cfOriginalReflectedRadius_ne31 x a.val.1 a.val.2⟩,cfOriginalCodimLocalExterior_zero31 G x.val edges v⟩

#print axioms cfOriginalCodimLocalExterior_zero31
#print axioms cfOriginalCodimOpenClosed31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
