import HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidClosureProject31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import Batteries.Tactic.OpenPrivate

/-! The actual labelled C̄₁,₁ forgetful map for a ground-target
codimension arc (not a top graph slot). It retains its original
upper source, that source's reflected copy and the original real
target. The map is the literal all-retained ARRTW projection on the
original closures; no smooth local coordinates are assumed here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open FaceCensus

open private cf31SumMap_injective
  from HigherReconstruction.DiagonalSection31CFOriginalDoubledOpenReads31

variable {b m : ℕ} {G : Codim b m}

def cf31ARRTWCodimGroundKeep31 (e : ↥G.arcs) (j : Fin m) :
    CFDoubleLabels31 0 1 ↪ CFDoubleLabels31 b m where
  toFun := cf31DoubleOpenLabelMap (fun _ : Fin 1 => e.val.1) (fun _ : Fin 1 => j)
  inj' := by
    have ha : Function.Injective (fun _ : Fin 1 => e.val.1) := fun _ _ _ => Subsingleton.elim _ _
    have hg : Function.Injective (fun _ : Fin 1 => j) := fun _ _ _ => Subsingleton.elim _ _
    exact cf31SumMap_injective ha (cf31SumMap_injective ha hg)

def cf31ARRTWCodimGroundOpen31 (e : ↥G.arcs) (j : Fin m)
    (U : CFConfPlus31 ℝ b m) : CFConfPlus31 ℝ 0 1 where
  air _ := U.air e.val.1
  real _ := U.real j
  positive _ := U.positive e.val.1
  distinct := by
    intro i k _
    have hi := i.isLt
    have hk := k.isLt
    exact Fin.ext (by omega)
  ordered := by
    intro i k h
    have he : k = i := Subsingleton.elim _ _
    exact ((lt_irrefl i) (he ▸ h)).elim

theorem cf31ARRTWCodimGroundOpen_read31 (e : ↥G.arcs) (j : Fin m) (U : CFConfPlus31 ℝ b m) :
    ∀ p, cf31DoubleOpenPoint (cf31ARRTWCodimGroundOpen31 e j U) p =
      cf31DoubleOpenPoint U (cf31ARRTWCodimGroundKeep31 e j p) := by
  rintro (i | (i | i)) <;> rfl

def cf31ARRTWCodimGroundForget31 (e : ↥G.arcs) (j : Fin m)
    (w : cf31ARRTWOpenEllipsoidClosure31 b m) : cf31ARRTWOpenEllipsoidClosure31 0 1 :=
  ⟨cf31ARRTWEllipsoidProduct_restrict31 (cf31ARRTWCodimGroundKeep31 e j) w.val,
    cf31ARRTWEllipsoidProduct_restrict_closure31 (cf31ARRTWCodimGroundKeep31 e j)
      (cf31ARRTWCodimGroundOpen31 e j) (cf31ARRTWCodimGroundOpen_read31 e j) w.property⟩

theorem cf31ARRTWCodimGroundForget_continuous31 (e : ↥G.arcs) (j : Fin m) :
    Continuous (cf31ARRTWCodimGroundForget31 e j) :=
  continuous_induced_rng.mpr
    ((cf31ARRTWEllipsoidProduct_restrict_continuous31 (cf31ARRTWCodimGroundKeep31 e j)).comp
      continuous_subtype_val)

theorem cf31ARRTWCodimGroundForget_open31 (e : ↥G.arcs) (j : Fin m) (U : CFConfPlus31 ℝ b m) :
    (cf31ARRTWCodimGroundForget31 e j
      ⟨cf31ARRTWOpenEllipsoid31 U,subset_closure ⟨U,rfl⟩⟩).val =
      cf31ARRTWOpenEllipsoid31 (cf31ARRTWCodimGroundOpen31 e j U) := by
  funext S
  apply Subtype.ext
  funext i
  exact (cf31ARRTWOpenEllipsoid_forget_read31 U (cf31ARRTWCodimGroundOpen31 e j U)
    (cf31ARRTWCodimGroundKeep31 e j) (cf31ARRTWCodimGroundOpen_read31 e j U) S i).symm

theorem cf31ARRTWCodimGroundKeep_target31 (e : ↥G.arcs) (j : Fin m)
    (h : e.val.2 = .inr j) :
    cf31ARRTWCodimGroundKeep31 e j (.inr (.inr 0)) = cf31A5CodimTargetLabel31 e := by
  change (Sum.inr (Sum.inr j) : CFDoubleLabels31 b m) = _
  rw [cf31A5CodimTargetLabel31,h]

#print axioms cf31ARRTWCodimGroundOpen_read31
#print axioms cf31ARRTWCodimGroundForget_continuous31
#print axioms cf31ARRTWCodimGroundForget_open31
#print axioms cf31ARRTWCodimGroundKeep_target31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
