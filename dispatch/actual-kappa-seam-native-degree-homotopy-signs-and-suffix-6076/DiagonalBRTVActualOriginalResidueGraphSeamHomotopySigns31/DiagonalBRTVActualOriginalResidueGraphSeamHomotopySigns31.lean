import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphSeamFaces31

/-! Two original face reads after the added mixed unit changes the
suspended degree by minus one. These are the two uncancelled
candidate terms in (H_{r+1}\delta_r) on the chosen word; no
agreement on the other faces is asserted here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u v
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {r q n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

private theorem originalResidueGraphSeamTwistPair31 {A : Type v} [AddCommGroup A]
    (t : ℤ) (z : A) :
    twist (t+1) (-twist t z) = z ∧ twist (t+1) (twist t z) = -z := by
  constructor
  · rw [twist_succ t]
    by_cases ht : t % 2 = 0 <;> simp [twist,ht]
  · rw [twist_succ t]
    by_cases ht : t % 2 = 0 <;> simp [twist,ht]

def originalResidueGraphSeamPrefix31 (V : Table.Walk (G) (.inl ()) (.inl ())) :
    Table.Walk (G) (.inr (K₀)) (.inl ()) :=
  V.append (Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
    (Table.Walk.nil (L:=(G)) (Sum.inr (K₀))))

theorem originalResidueGraphSeamPrefix_deg31 (V : Table.Walk (G) (.inl ()) (.inl ())) :
    (originalResidueGraphSeamPrefix31 S V).deg = V.deg+(0-1) := by
  let a : Table.Walk (G) (.inr (K₀)) (.inl ()) :=
    Table.Walk.cons (p:=0) (Table.Graph.seam (F) ()).val
      (Table.Walk.nil (L:=(G)) (Sum.inr (K₀)))
  change (V.append a).deg = V.deg+(0-1)
  exact (deg_append V a).trans
    (congrArg (fun d : ℤ => V.deg+d) (show a.deg=0-1 from rfl))

theorem originalResidueGraph_seam_following_homotopy_sign31 {X Z : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom X (K₀)).X q) (W : Table.Walk (G) (.inr Z) (.inr X))
    (h : V.deg+(0-1+(q-1+W.deg))+r+1=n) :
    twist (V.deg+r) (-following f V (Table.Graph.seam (F) ()).val (.cons b W) h) =
      Slot f V W (p:=q) (by omega) b := by
  rw [following_cons,originalResidueGraph_seam_collapse31 S f V b W h]
  let z : ((G).hom (.inr Z) (.inl ())).X n := Slot f V W (p:=q) (by omega) b
  have hs := (originalResidueGraphSeamTwistPair31 (V.deg+r+(0-1)) z).1
  have ht : V.deg+r+(0-1)+1=V.deg+r := by omega
  rw [ht] at hs
  exact hs

theorem originalResidueGraph_seam_right_final_homotopy_sign31 {X : S.supported.Obj}
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (b : (S.supported.dg.hom X (K₀)).X q)
    (e : (originalResidueGraphSeamPrefix31 S V).deg+r+q=n) :
    twist (V.deg+r) (-finalFace f (originalResidueGraphSeamPrefix31 S V) b (by omega)) =
      -(G).m (a:=.inr X) (b:=.inr (K₀)) (c:=.inl ()) e
        (f (originalResidueGraphSeamPrefix31 S V) rfl) b := by
  let Vₖ := originalResidueGraphSeamPrefix31 S V
  let t := Vₖ.deg+r
  let z : ((G).hom (.inr X) (.inl ())).X n :=
    (G).m (a:=.inr X) (b:=.inr (K₀)) (c:=.inl ()) e (f Vₖ rfl) b
  have ht : t+1=V.deg+r := by
    change (originalResidueGraphSeamPrefix31 S V).deg+r+1=V.deg+r
    rw [originalResidueGraphSeamPrefix_deg31 S V]
    omega
  have eₖ : Vₖ.deg+r+q=n := e
  have hfₖ : Vₖ.deg+(q-1+0)+r+1=n := by omega
  have he : finalFace f Vₖ b hfₖ = -twist t z := rfl
  change twist (V.deg+r) (-finalFace f Vₖ b hfₖ) = -z
  rw [he,neg_neg]
  have hs := (originalResidueGraphSeamTwistPair31 t z).2
  rw [ht] at hs
  exact hs

#print axioms originalResidueGraphSeamPrefix_deg31
#print axioms originalResidueGraph_seam_following_homotopy_sign31
#print axioms originalResidueGraph_seam_right_final_homotopy_sign31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
