import HigherReconstruction.DiagonalWalkPair

/-! Keller 4.4--4.6 on the chosen twist: evaluation of its graph bimodule's
left action at the actual identity gives the original mixed matrix inclusion
on all four Hom complexes. This is NOT a claim that the right inclusion of
categories is a quasi-equivalence. No hypothesis about Hochschild groups. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian
open DiagonalTower DiagonalPowerBoxes PointRecovery PointRecovery.Morita Table.Graph
universe u v a b
variable {k : Type u} [Field k]

private theorem preAtRealSeamRead25 {S : Type a} {T : Type b}
    {L : Table.{u,v,a} k S} {M : Table.{u,v,b} k T} (F : L.Embedding M)
    (i j : S) (n : ℤ) (x : (L.hom i j).X n) :
    (Table.pre (L:=glue F) (.inl j) (seam F i)).app n x =
      (F.arrow.f i j).app n x :=
  (M.unit ((F.arrow.f i j).app n x)).2

private theorem preAtRealSeamQuasi25 {S : Type a} {T : Type b}
    {L : Table.{u,v,a} k S} {M : Table.{u,v,b} k T} (F : L.Embedding M) (i j : S) :
    Quasi (Table.pre (L:=glue F) (.inl j) (seam F i)) := by
  have h := F.arrow.quasi i j
  constructor
  · intro n y hy
    obtain ⟨x,hx,z,e⟩ := h.lift n y hy
    exact ⟨x,hx,z,(congrArg (fun t => t + (M.hom (F.obj i) (F.obj j)).d n z)
      (preAtRealSeamRead25 F i j (n+1) x)).trans e⟩
  · rintro n x hx ⟨z,e⟩
    exact h.detect n x hx ⟨z,e.trans (preAtRealSeamRead25 F i j (n+1) x)⟩

variable [CharZero k] {I : Type v} [Fintype I] [DecidableEq I]
  {T : Finset I} {b : I → P k I} (C : Chart T b) (W : Potential k T)
local notation "F₀" => (C.supportedPair C.supported W)
local notation "tt" => (deform C.ad W.order W.weight)

/-- Apply with W := (L.cancel (le_antisymm L.rank L'.rank)).choose. There is
no nonzero/distinctness condition on the two object labels. The second
formula identifies Keller's Yoneda test with move after the actual reduced
inclusion on exactly the scalars (0,-1), including the two mixed pairs. -/
theorem originalChosenTwistGraphRepresentableUnit25 (i j : Bool) :
    Quasi (Table.pre (L:=glue F₀) (.inl j) (seam F₀ i)) ∧
    ∀ (n : ℤ) (x : ((C.pairTable W).dg.hom i j).X n),
      (Table.pre (L:=glue F₀) (.inl j) (seam F₀ i)).app n x =
        (AdaptedPair.move C.hb tt (if i then -1 else 0) (if j then -1 else 0)).app n
          (((deform C.ad W.order W.weight).inclusion (if i then -1 else 0) (if j then -1 else 0)).app n x) :=
  ⟨preAtRealSeamQuasi25 F₀ i j,preAtRealSeamRead25 F₀ i j⟩

#print axioms originalChosenTwistGraphRepresentableUnit25
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
