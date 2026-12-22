import HigherReconstruction.HHBarCanonicalGrade

/-!
# §4: the gauge Bianchi identity in the common dg target

For odd cochains A,B and an even H write L = B−A−D H+B⋆H−H⋆A.
If the right twisting equation is true up to C, the identity below
expresses dL on a new word in terms of C and strictly shorter defects.
Products are the actual signed deconcatenation convolutions.
-/
noncomputable section
namespace HigherReconstruction.HHBarMap.DGSide.Lift
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHPrimitive
open scoped TensorProduct
universe u
variable {k I J R R' A S Q : Type u} [Field k]
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A S} {P : DGSide M Q} {c : ℤ}
  {N : Model k I R} {N' : Model k J R'}

variable (N) (d : Q →ₗ[k] Q) (A₀ B₀ H C : Words k I →ₗ[k] Q)

def residual : Words k I →ₗ[k] Q :=
  B₀ - A₀ - d.comp H + H.comp N.b + conv (LinearMap.mul k Q) B₀ H -
    conv (LinearMap.mul k Q) (H.comp (parity N.g)) A₀

private theorem assoc (f g h : Words k I →ₗ[k] Q) :
    conv (LinearMap.mul k Q) (conv (LinearMap.mul k Q) f g) h =
      conv (LinearMap.mul k Q) f (conv (LinearMap.mul k Q) g h) :=
  conv_assoc _ _ (LinearMap.mul k Q) _ (fun a b c => mul_assoc a b c) f g h

set_option maxHeartbeats 1600000 in
theorem gauge_bianchi
    (sq : d.comp d = 0)
    (ma : d.comp A₀ = quadratic N.g A₀ - A₀.comp N.b)
    (mb : d.comp B₀ = quadratic N.g B₀ - C - B₀.comp N.b)
    (lb : d.comp (conv (LinearMap.mul k Q) B₀ H) =
      conv (LinearMap.mul k Q) (d.comp B₀) H -
      conv (LinearMap.mul k Q) (B₀.comp (parity N.g)) (d.comp H))
    (lh : d.comp (conv (LinearMap.mul k Q) (H.comp (parity N.g)) A₀) =
      conv (LinearMap.mul k Q) ((d.comp H).comp (parity N.g)) A₀ +
      conv (LinearMap.mul k Q) H (d.comp A₀)) :
    let L := residual N d A₀ B₀ H
    d.comp L + L.comp N.b =
      conv (LinearMap.mul k Q) (B₀.comp (parity N.g)) L +
      conv (LinearMap.mul k Q) (L.comp (parity N.g)) A₀ - C -
      conv (LinearMap.mul k Q) C H := by
  intro L
  have pc : Coal (parity (k:=k) N.g) := parity_coal _
  have ss : N.b.comp N.b = 0 := N.square
  have d2 : d.comp (d.comp H) = 0 := by rw [← LinearMap.comp_assoc,sq,LinearMap.zero_comp]
  unfold L residual
  simp only [LinearMap.comp_add,LinearMap.comp_sub,LinearMap.sub_comp,LinearMap.add_comp]
  rw [lb,lh,d2,conv_b,conv_b,conv_pre _ _ _ pc,conv_pre _ _ _ pc]
  simp only [ma,mb,quadratic,LinearMap.comp_assoc,ss,LinearMap.comp_zero,
    parity_b,parity_sq,LinearMap.comp_neg,LinearMap.comp_id,conv_neg₁,
    conv_add₁,conv_add₂,conv_sub₁,conv_sub₂,assoc]
  abel

variable {N}

theorem twist_defect {f : List I → Letters k J} (gr : Graded N.g N'.g f)
    (V : Words k J →ₗ[k] Q)
    (eq : V.comp N'.b = -(d.comp V) + quadratic N'.g V) :
    d.comp (V.comp (expand f)) = quadratic N.g (V.comp (expand f)) -
      V.comp (defect (expand f) N.b N'.b) - (V.comp (expand f)).comp N.b := by
  have e := congrArg (fun L : Words k J →ₗ[k] Q => L.comp (expand f)) eq
  dsimp only at e
  rw [LinearMap.add_comp,LinearMap.neg_comp,quadratic,
    conv_pre _ _ _ (expand_is_coalgebra f),LinearMap.comp_assoc (expand f) (parity N'.g),
    parity_expand gr] at e
  simp only [LinearMap.comp_assoc] at e
  rw [defect,LinearMap.comp_sub,e]
  simp only [LinearMap.comp_assoc,quadratic]
  abel

#print axioms gauge_bianchi
#print axioms twist_defect
end HigherReconstruction.HHBarMap.DGSide.Lift

