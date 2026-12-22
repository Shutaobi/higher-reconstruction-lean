import HigherReconstruction.HHCellLayerAtoms

/-!
# Both source action conditions are consequences, not data

These are exactly the `SourceActions` required by the strict-lift
construction, for the indicated action of R ⊗ Rᵒᵖ on the full layer.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Layer
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone

universe u
variable {k R Q A B : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  {M : Model k A R} {N : Model k B R} (P : DGSide N Q) (t : Transition M N)
  (hm : M.d₁ = 0) (qi : Function.Bijective (Unary.onH (M.d₁_unary N t.amap))) (q : ℤ)


variable (hP : HHSemi.Presents P)

theorem source (coords : Function.Bijective M.zeroCoordinates) :
    letI := envModule P t hm q hP qi
    letI := envTower P t hm qi q hP
    SourceActions M q := by
  letI := envModule P t hm q hP qi
  letI := envTower P t hm qi q hP
  constructor
  · intro r
    obtain ⟨x,hx⟩ := coords.surjective r
    exact ⟨x.val,hx⟩
  · intro a ha x
    let L := (targetPair M.g M.m (Finsupp.single a 1)).comp (out k M.g q)
    let H := (out k M.g q).comp ((actions k R (Top k M.g q)).left (M.proj (Finsupp.single a 1)))
    apply LinearMap.congr_fun (show L = H from ?_) x
    exact top_ext L H fun b hb => congrArg Subtype.val (prod_left P t hm qi q hP a ha b hb)
  · intro a ha x
    let L := ((targetPair M.g M.m).flip (Finsupp.single a 1)).comp (out k M.g q)
    let H := (out k M.g q).comp ((actions k R (Top k M.g q)).right (M.proj (Finsupp.single a 1)))
    apply LinearMap.congr_fun (show L = H from ?_) x
    exact top_ext L H fun b hb => congrArg Subtype.val (prod_right P t hm qi q hP a ha b hb)

end HigherReconstruction.HHPrimitive.Layer
