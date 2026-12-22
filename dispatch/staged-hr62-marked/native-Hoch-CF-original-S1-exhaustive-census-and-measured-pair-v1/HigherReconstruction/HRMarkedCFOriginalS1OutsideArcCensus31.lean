import HigherReconstruction.HRMarkedCFOriginalS1ActualRowOrder31

/-! At the actual planar degree, the complementary original arcs
have exactly the genuine outer chart dimension. Thus an outside
enumeration exists on the same original arcs; no separate expected
size or unlabeled replacement is needed. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} (S : Finset (Fin (b+1))) (G : Codim b m)
set_option maxHeartbeats 1500000

def cfOriginalS1ActualInsideIndexType31 :
    {e : ↥G.arcs // e.val ∈ internal G S ∅} ≃ ↥(internal G S ∅) where
  toFun e := ⟨e.val.val,e.property⟩
  invFun e := ⟨⟨e.val,(Finset.mem_filter.mp e.property).1⟩,e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cfOriginalS1OutsideArcs_count31 (hS : 2≤S.card)
    (h : (internal G S ∅).card = 2*S.card-3) :
    Fintype.card (CFOriginalS1OutsideArcs31 S G) = CFOriginalS1OuterArity31 (m:=m) S := by
  have hc := Fintype.card_subtype_compl (fun e : ↥G.arcs => e.val ∈ internal G S ∅)
  change Fintype.card (CFOriginalS1OutsideArcs31 S G) =
    Fintype.card (↥G.arcs) - Fintype.card {e : ↥G.arcs // e.val ∈ internal G S ∅} at hc
  rw [Fintype.card_coe,Fintype.card_congr (cfOriginalS1ActualInsideIndexType31 S G),Fintype.card_coe,h] at hc
  have hg := G.card
  rw [Angle.dimension] at hg
  have hd := (cfOriginalS1FaceDimensions_marked31 (m:=m) S hS).2
  unfold CFOriginalS1OuterArity31
  omega

def cfOriginalS1OutsideArcs_index31 (hS : 2≤S.card)
    (h : (internal G S ∅).card = 2*S.card-3) :
    Fin (CFOriginalS1OuterArity31 (m:=m) S) ≃ CFOriginalS1OutsideArcs31 S G :=
  Fintype.equivOfCardEq ((Fintype.card_fin _).trans (cfOriginalS1OutsideArcs_count31 S G hS h).symm)

#print axioms cfOriginalS1OutsideArcs_count31
#print axioms cfOriginalS1OutsideArcs_index31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
