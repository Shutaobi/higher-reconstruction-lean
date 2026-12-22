import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphLeftSeamCollapse31

/-! Two consecutive seam positions in the original residue graph.
Collapsing (a_L,e_κ) and (e_κ,a_R) gives precisely the same mixed
slot of the same cochain. The native insertion-prefix factors
turn those two faces into opposite values. This is one local
anchor-slide cancellation, not a global homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {p r n : ℤ} {Y : S.supported.Obj}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S

theorem originalResidueGraph_adjacent_seam_anchors_cancel31
    (f : TermsAt (G) r) (V : Table.Walk (G) (.inl ()) (.inl ()))
    (a : (S.supported.dg.hom (K₀) (K₀)).X p)
    (W : Table.Walk (G) (.inr Y) (.inr (K₀)))
    (h : V.deg+(p-1+W.deg)+r=n) :
    let hL : V.deg+(p-1+(0-1+W.deg))+r+1=n := by omega
    let hR : V.deg+(0-1+(p-1+W.deg))+r+1=n := by omega
    twist (V.deg+(p-1)+r-1)
      (collapse f V (p:=p) (q:=0) (d:=.inl ()) (u₀:=.inr (K₀))
        (show ((G).hom (.inl ()) (.inl ())).X p from a) (Table.Graph.seam (F) ()).val W hL) +
    twist (V.deg+r-1)
      (collapse f V (p:=0) (q:=p) (d:=.inr (K₀)) (u₀:=.inr (K₀))
        (Table.Graph.seam (F) ()).val
        (show ((G).hom (.inr (K₀)) (.inr (K₀))).X p from a) W hR) = 0 := by
  intro hL hR
  let t := V.deg+r+(p-1)
  let u := V.deg+r+(0-1)
  let z : ((G).hom (.inr Y) (.inl ())).X n := Slot f V W (p:=p) h
    (show ((G).hom (.inr (K₀)) (.inl ())).X p from a)
  have eL : V.deg+(p-1)+r-1=t-1 := by dsimp only [t]; omega
  have eR : V.deg+r-1=u := by dsimp only [u]; omega
  have leftTwist : twist (t-1) (twist t z) = -z := by
    by_cases ht : t%2=0
    · have h' : (t-1)%2≠0 := by omega
      simp [twist,ht,h']
    · have h' : (t-1)%2=0 := by omega
      simp [twist,ht,h']
  have rightTwist : twist u (twist u z) = z := by
    by_cases hu : u%2=0 <;> simp [twist,hu]
  have leftRead : collapse f V (p:=p) (q:=0) (d:=.inl ()) (u₀:=.inr (K₀))
      (show ((G).hom (.inl ()) (.inl ())).X p from a) (Table.Graph.seam (F) ()).val W hL =
      twist t z := originalResidueGraph_left_before_seam_collapse31 S f V a W hL
  have rightRead : collapse f V (p:=0) (q:=p) (d:=.inr (K₀)) (u₀:=.inr (K₀))
      (Table.Graph.seam (F) ()).val (show ((G).hom (.inr (K₀)) (.inr (K₀))).X p from a) W hR =
      twist u z := originalResidueGraph_seam_collapse31 S f V a W hR
  calc
    _ = twist (V.deg+(p-1)+r-1) (twist t z) + twist (V.deg+r-1) (twist u z) :=
      congrArg₂ (fun x y : ((G).hom (.inr Y) (.inl ())).X n => x+y)
        (congrArg (twist (V.deg+(p-1)+r-1)) leftRead)
        (congrArg (twist (V.deg+r-1)) rightRead)
    _ = twist (t-1) (twist t z) + twist u (twist u z) := by rw [eL,eR]
    _ = -z+z := congrArg₂ (fun x y : ((G).hom (.inr Y) (.inl ())).X n => x+y) leftTwist rightTwist
    _ = 0 := neg_add_cancel z

#print axioms originalResidueGraph_adjacent_seam_anchors_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
