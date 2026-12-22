import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualChildGraftStep31
import Batteries.Tactic.OpenPrivate

/-! Original ARRTW §3.2 Eq. (6) uses centers of mass of named
children and their siblings. Reading a subcluster mean through
a parent's actual affine-normalized factor does not change the
leaf multiplicities. This is the exact open relation used before
extending the ratio across a collapsing outer scale. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

open private cf31ARRTWClusterCenter_affine31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWNestedOverlap31
open private cf31ARRTWClusterCenter_map31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31
open private cf31ARRTWOpenClusterToRaw31
  from HigherReconstruction.DiagonalSection31CFOriginalARRTWEllipsoidForget31

variable {b n : ℕ}

/-- A true leaf-index read in the retained parent, including when the
subset is a singleton. The mean is over those original labels. -/
def cf31ARRTWChildCenterIn31 (B : CF31ARRTWRetainedSubset31 b n)
    (S : Finset (CFDoubleLabels31 b n)) (hSB : S ⊆ B.val) (w : CF31ARRTWEllipsoidProduct31 b n) :
    ℝ × ℝ :=
  cf31ARRTWClusterCenter31 (Finset.univ : Finset (↥S))
    (fun i => (w B).val ⟨i.val,hSB i.property⟩)

private theorem cf31ARRTWCenterSubtype31 (S : Finset (CFDoubleLabels31 b n))
    (z : CFDoubleLabels31 b n → ℝ × ℝ) :
    cf31ARRTWClusterCenter31 (Finset.univ : Finset (↥S)) (fun i => z i.val) =
      cf31ARRTWClusterCenter31 S z := by
  let σ : ↥S ↪ CFDoubleLabels31 b n := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (Finset.univ : Finset (↥S)).map σ = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
      change j.val = i at hj
      exact hj ▸ j.property
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  exact (cf31ARRTWClusterCenter_map31 Finset.univ σ z).symm.trans
    (congrArg (fun S => cf31ARRTWClusterCenter31 S z) eq)

theorem cf31ARRTWChildCenterIn_open31 (U : CFConfPlus31 ℝ b n)
    (B : CF31ARRTWRetainedSubset31 b n)
    (S : Finset (CFDoubleLabels31 b n)) (hS : S.Nonempty) (hSB : S ⊆ B.val) :
    let z := cf31DoubleOpenPoint U
    let r := cf31ARRTWClusterRadius31 B.val z
    cf31ARRTWClusterCenter31 S z =
      cf31ARRTWClusterCenter31 B.val z +
        r • cf31ARRTWChildCenterIn31 B S hSB (cf31ARRTWOpenEllipsoid31 U) := by
  intro z r
  let a := cf31ARRTWClusterCenter31 B.val z
  have hr : 0 < r := cf31ARRTWClusterRadius_pos31 B.val B.property z (cf31DoubleOpenPoint_injective U)
  have hB : B.val.Nonempty := hS.mono hSB
  have hT : (Finset.univ : Finset (↥S)).Nonempty := by
    obtain ⟨i,hi⟩ := hS
    exact ⟨⟨i,hi⟩,Finset.mem_univ _⟩
  let v (i : ↥S) := (cf31ARRTWOpenEllipsoid31 U B).val ⟨i.val,hSB i.property⟩
  have e : (fun i : ↥S => z i.val) = fun i => a+r • v i := by
    funext i
    let j : ↥B.val := ⟨i.val,hSB i.property⟩
    have read : v i = r⁻¹ • (z i.val-a) :=
      (cf31ARRTWOpenEllipsoid_at31 U B j).trans (cf31ARRTWOpenClusterToRaw31 U B.val hB j.val)
    rw [read,smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_comm,sub_add_cancel]
  calc
    _ = cf31ARRTWClusterCenter31 (Finset.univ : Finset (↥S)) (fun i => z i.val) :=
      (cf31ARRTWCenterSubtype31 S z).symm
    _ = cf31ARRTWClusterCenter31 Finset.univ (fun i => a+r • v i) :=
      congrArg (cf31ARRTWClusterCenter31 Finset.univ) e
    _ = _ := cf31ARRTWClusterCenter_affine31 Finset.univ v a r hT

#print axioms cf31ARRTWChildCenterIn_open31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
