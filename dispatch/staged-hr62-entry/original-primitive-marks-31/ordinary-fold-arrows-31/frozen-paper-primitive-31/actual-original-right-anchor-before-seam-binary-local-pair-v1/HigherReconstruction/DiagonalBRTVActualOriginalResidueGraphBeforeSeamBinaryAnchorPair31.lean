import HigherReconstruction.DiagonalBRTVActualOriginalResidueGraphBeforeSeamBinaryMergeAnchor31

/-! One before-seam left binary face of H(d f) paired with the
chosen merged-anchor summand of d(H f). Both use the exact
original merged-anchor coefficient. This is one local signed
pair and does not assert an all-word homotopy. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
open PointRecovery PointRecovery.Morita DiagonalWeights
open Table.Walk
universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
variable (S : Singularity k R) {Y : S.supported.Obj} {s t : Unit} {p q r n : ℤ}
local notation "G" => originalResidueGraph31 S
local notation "F" => originalResidueFullSingleton31 S
local notation "K₀" => originalResidueInSupport31 S
local notation "LC" => Table.single (S.supported.dg.atLabel (K₀))
local notation "J" => Table.Graph.right (F)
local notation "I" => Table.Graph.left (F)
local notation "D" => S.supported.dg

private theorem nativeBeforeSeamBinaryPair_sign31 {A : Type*} [AddCommGroup A]
    (t i : ℤ) (z : A) :
    twist t (-twist i z) + (-twist (i-1) (twist t z)) = 0 := by
  have e : i-1+1=i := by ring
  have hi := twist_succ (i-1) z
  rw [e] at hi
  rw [hi,neg_neg]
  have hc : twist t (twist (i-1) z) = twist (i-1) (twist t z) := by
    by_cases a : t%2=0
    · simp only [twist,if_pos a]
    · by_cases b : (i-1)%2=0
      · simp only [twist,if_neg a,if_pos b]
      · simp only [twist,if_neg a,if_neg b]
  rw [hc,add_neg_cancel]

theorem originalResidueGraphBeforeSeamBinaryAnchorPair_cancel31 (f : TermsAt (G) r)
    (P : Table.Walk (G) (.inl ()) (.inl ())) (a : ((LC).hom () ()).X p)
    (b : ((LC).hom () ()).X q) (Q V : Table.Walk (LC) () ()) (U : Table.Walk (D) Y (K₀))
    (h : P.deg+(p-1+(q-1+(originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U).deg))+r+1=n) :
    let P₀ := originalResidueGraphBeforeSeamPairPrefix31 S P a b Q
    let K := originalResidueGraphBeforeSeamBinaryMergedPrefix31 S P a b Q
    let T := originalResidueGraphLeftAnchorWord31 S V (Q.map (I)) U
    let g := following (L:=(G)) (p:=p) (n:=n) f P (originalResidueGraphStayedLeftLetter31 S a)
      (Table.Walk.cons (p:=q) (originalResidueGraphStayedLeftLetter31 S b) T)
      (show P.deg+(p-1+(q-1+T.deg))+r+1=n from h)
    let z := originalResidueGraphLeftAnchorRow31 S f V K U
      (originalResidueGraphBeforeSeamBinaryMergedRow_grade31 S P a b Q V U h)
    twist (P₀.deg+r) (-g) + (-twist (P.deg+(r-1)+(p-1)) z) = 0 := by
  intro P₀ K T g z
  let c := originalResidueGraphBeforeSeamBinaryMergedAnchorCoeff31 S f P a b Q V U h
  let t₀ := P₀.deg+r
  let i := P.deg+r+(p-1)
  have eG : g=twist i c := originalResidueGraphBeforeSeamBinaryFollowing_mergedAnchor31 S f P a b Q V U h
  have eK : K.deg=P₀.deg+1 := originalResidueGraphBeforeSeamMergePrefix_deg31 S P a b Q
  have et : K.deg+r-1=t₀ := by dsimp only [t₀]; rw [eK]; ring
  have ei : P.deg+(r-1)+(p-1)=i-1 := by dsimp only [i]; ring
  have eZ : z=twist t₀ c :=
    (originalResidueGraphBeforeSeamBinaryMergedRow_read31 S f P a b Q V U h).trans
      (congrArg (fun k : ℤ => twist k c) et)
  calc
    _ = twist t₀ (-twist i c) + (-twist (P.deg+(r-1)+(p-1)) (twist t₀ c)) :=
      congrArg₂ (fun x y : ((G).hom (.inr Y) (.inl ())).X n => x+y)
        (congrArg (fun x => twist t₀ (-x)) eG)
        (congrArg (fun x => -twist (P.deg+(r-1)+(p-1)) x) eZ)
    _ = _ := by rw [ei]; exact nativeBeforeSeamBinaryPair_sign31 t₀ i c

#print axioms originalResidueGraphBeforeSeamBinaryAnchorPair_cancel31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity
end
