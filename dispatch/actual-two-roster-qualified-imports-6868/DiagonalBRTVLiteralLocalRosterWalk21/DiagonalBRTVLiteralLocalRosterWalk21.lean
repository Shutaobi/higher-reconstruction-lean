import HigherReconstruction.MFMiddle
import HigherReconstruction.DiagonalBRTVLiteralDGPathRoster21

/-! Use the same strictly unital answer at every visit to a vertex in one
finite roster. Old Walk needs a total function into bare Frame, but outside
the roster it needs no transfer and does not use the default frame. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap COS
open HHBarMap.DGSide
open scoped Classical
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 4300

variable {k : Type} [Field k]

abbrev RosterAnswers21 (T : Finset (AlgebraDG k)) :=
  ∀ (Z : Live k), Z.val ∈ T → Answer (chosenBasis Z)

def rosterAnswersOfLH21 (T : Finset (AlgebraDG k))
    (d : ∀ (Z : Live k), Z.val ∈ T → LHAt Z (chosenBasis Z)) :
    RosterAnswers21 T :=
  fun Z hz => Classical.choice (LHAt.use (chosenBasis Z) (d Z hz))

variable (T : Finset (AlgebraDG k)) (D : RosterAnswers21 T)

def rosterFrame21 (Z : Live k) : Frame Z :=
  if hz : Z.val ∈ T then (D Z hz).fibre.frame
  else frame Z (fun _ => 0)

theorem rosterFrame_on21 (Z : Live k) (hz : Z.val ∈ T) :
    rosterFrame21 T D Z = (D Z hz).fibre.frame := by
  simp only [rosterFrame21, dif_pos hz]

def rosterUp21 (Z : Live k) (hz : Z.val ∈ T) :
    Up (chosenBasis Z) (rosterFrame21 T D Z) := by
  rw [rosterFrame_on21 T D Z hz]
  exact (D Z hz).fibre.up

def rosterDown21 (Z : Live k) (hz : Z.val ∈ T) :
    Down (chosenBasis Z) (rosterFrame21 T D Z) := by
  rw [rosterFrame_on21 T D Z hz]
  exact (D Z hz).fibre.down

def walk_of_roster21 {A B : AlgebraDG k}
    (p : Zigzag A B) (ha : Nontrivial (COS.H A 0)) :
    dgPathRoster21 p ⊆ T → (hb : Nontrivial (COS.H B 0)) →
    Walk (rosterFrame21 T D) (X:=⟨A,ha⟩) (Y:=⟨B,hb⟩) p := by
  induction p with
  | nil =>
    intro _ _
    exact Walk.nil ⟨A,ha⟩
  | @fwd B C p e ih =>
    intro hp hb
    let b := alongLive (⟨A,ha⟩ : Live k) p
    let z : Live k := ⟨C,hb⟩
    have old : dgPathRoster21 p ⊆ T := by
      intro x hx
      apply hp
      rw [dgPathRoster_fwd21, Finset.mem_insert]
      exact Or.inr hx
    exact Walk.fwd (Y:=b) e (ih old b.property)
      (rosterUp21 T D b (old (dgPathRoster_stop21 p)))
      (rosterDown21 T D z (hp (dgPathRoster_stop21 (p.fwd e))))
  | @bwd B C p e ih =>
    intro hp hb
    let b := alongLive (⟨A,ha⟩ : Live k) p
    let z : Live k := ⟨C,hb⟩
    have old : dgPathRoster21 p ⊆ T := by
      intro x hx
      apply hp
      rw [dgPathRoster_bwd21, Finset.mem_insert]
      exact Or.inr hx
    exact Walk.bwd (Y:=b) e (ih old b.property)
      (rosterUp21 T D z (hp (dgPathRoster_stop21 (p.bwd e))))
      (rosterDown21 T D b (old (dgPathRoster_stop21 p)))

#print axioms rosterAnswersOfLH21
#print axioms rosterFrame_on21
#print axioms rosterUp21
#print axioms rosterDown21
#print axioms walk_of_roster21
end HigherReconstruction.HHPrimitive.Anchor.Local.NativeMiddle
end
