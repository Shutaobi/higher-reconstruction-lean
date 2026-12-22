import HigherReconstruction.DiagonalAngularFaceParametric

/-! The literal Type-(a) target contraction has exactly its actual
Leibniz choices: a surviving target has one forced preimage, whereas
the new real marker has precisely the original cluster vertices. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
set_option maxHeartbeats 1410000

def cfOriginalS2CollapseTarget31 (v : Vertex b m) : Option (Vertex b m) :=
  if inside F.aerials F.grounds v then none else some v

def cfOriginalS2CollapseArc31 (e : Arc b m) : Fin (b+1) × Option (Vertex b m) :=
  (e.1,cfOriginalS2CollapseTarget31 F e.2)

theorem cfOriginalS2CollapseArc_onOriginal31 (e : ↥G.arcs) :
    cfOriginalS2CollapseArc31 F e.val = F.contracted e := rfl

theorem cfOriginalS2CollapseTarget_none31 (v : Vertex b m) :
    cfOriginalS2CollapseTarget31 F v = none ↔ inside F.aerials F.grounds v := by
  by_cases h : inside F.aerials F.grounds v <;> simp [cfOriginalS2CollapseTarget31,h]

theorem cfOriginalS2CollapseTarget_some31 (v q : Vertex b m) :
    cfOriginalS2CollapseTarget31 F v = some q ↔ v=q ∧ ¬inside F.aerials F.grounds q := by
  constructor
  · intro e
    by_cases h : inside F.aerials F.grounds v
    · rw [cfOriginalS2CollapseTarget31,if_pos h] at e
      cases e
    · have hv : v=q := Option.some.inj (by simpa only [cfOriginalS2CollapseTarget31,if_neg h] using e)
      exact ⟨hv,hv ▸ h⟩
  · rintro ⟨rfl,h⟩
    rw [cfOriginalS2CollapseTarget31,if_neg h]

def CFOriginalS2LeibnizTarget31 (t : Option (Vertex b m)) : Type :=
  match t with
  | none => {v : Vertex b m // inside F.aerials F.grounds v}
  | some q => {_u : Unit // ¬inside F.aerials F.grounds q}

def cfOriginalS2LeibnizTarget_equiv31 (t : Option (Vertex b m)) :
    {v : Vertex b m // cfOriginalS2CollapseTarget31 F v = t} ≃ CFOriginalS2LeibnizTarget31 F t := by
  cases t with
  | none =>
    exact
      { toFun v := ⟨v.val,(cfOriginalS2CollapseTarget_none31 F v.val).mp v.property⟩
        invFun v := ⟨v.val,(cfOriginalS2CollapseTarget_none31 F v.val).mpr v.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  | some q =>
    exact
      { toFun v := ⟨(),((cfOriginalS2CollapseTarget_some31 F v.val q).mp v.property).2⟩
        invFun v := ⟨q,(cfOriginalS2CollapseTarget_some31 F q q).mpr ⟨rfl,v.property⟩⟩
        left_inv v := Subtype.ext ((cfOriginalS2CollapseTarget_some31 F v.val q).mp v.property).1.symm
        right_inv _ := Subtype.ext (Subsingleton.elim _ _) }

#print axioms cfOriginalS2CollapseArc_onOriginal31
#print axioms cfOriginalS2CollapseTarget_none31
#print axioms cfOriginalS2CollapseTarget_some31
#print axioms cfOriginalS2LeibnizTarget_equiv31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
