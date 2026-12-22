import HigherReconstruction.HHBarCharBiActualHomogeneousFullCellRead

/-! The literal homogeneous source cell is the normalized action on the
original middle generator. In particular the raw Finsupp extension reads
back its input at that exact unit, before any balance assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalRight DiagonalOrdinary DiagonalWeights
  DiagonalTensor FormalDiagonalHessian

universe u v
variable {k : Type u} [Field k] {A I : Type v} [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k} (F : Frame D B)
variable {b : I → P k I} (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q))

theorem actualHomogeneousSourceCell_twistRead (n : ℕ) {r s t q : ℤ}
    (e : s+t+r=q)
    (a : B.c.X r) (w : (actualMiddleComplex D n).X s) (c : B.c.X t) :
    actualHomogeneousSourceCell F α hi n e a w c =
      twist (r*(s+t)) (actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
        (actualNormalizedSlotTensor rfl c a) (frameActualMiddleAt D F.unit n s w)) := by
  let z := actualTopEnvelopeAct F α hi n (show s+(t+r)=q by omega)
    (actualNormalizedSlotTensor rfl c a) (frameActualMiddleAt D F.unit n s w)
  change koszulSign k (r*(s+t)) • z = twist (r*(s+t)) z
  exact (twist_as_sign (k:=k) _ _).symm

variable (N : ModuleR (enveloped α hi).source)

theorem extendActualMiddleEnvelope_unitRead (n : ℕ) (p s : ℤ)
    (f : ∀ q : ℤ, (actualMiddleComplex D n).X q →ₗ[k] (N.c ()).X (p+q))
    (w : (actualMiddleComplex D n).X s) :
    extendActualMiddleEnvelope F N n p s f (frameActualMiddleAt D F.unit n s w) = f s w := by
  let e : s+0+0=s := by omega
  let z := frameActualMiddleAt D F.unit n s w
  let u₀ := actualNormalizedSlotTensor (rfl : (0:ℤ)+0=0) B.u B.u
  have hu : u₀ = (enveloped α hi).u := rfl
  have hs : actualHomogeneousSourceCell F α hi n e B.u w B.u = z := by
    calc
      _ = twist ((0:ℤ)*(s+0)) (actualTopEnvelopeAct F α hi n (add_zero s) u₀ z) :=
        actualHomogeneousSourceCell_twistRead F α hi n e B.u w B.u
      _ = twist (0:ℤ) (actualTopEnvelopeAct F α hi n (add_zero s) u₀ z) :=
        congrArg (fun j : ℤ => twist j (actualTopEnvelopeAct F α hi n (add_zero s) u₀ z))
          (zero_mul (s+0))
      _ = twist (0:ℤ) (actualTopEnvelopeAct F α hi n (add_zero s) (enveloped α hi).u z) :=
        congrArg (fun x : (total B.c B.c).X 0 =>
          twist (0:ℤ) (actualTopEnvelopeAct F α hi n (add_zero s) x z)) hu
      _ = twist (0:ℤ) z :=
        congrArg (DiagonalWeights.twist (0:ℤ)) (actualTopEnvelopeAct_unit F α hi n s z)
      _ = z := if_pos rfl
  calc
    _ = extendActualMiddleEnvelope F N n p s f
        (actualHomogeneousSourceCell F α hi n e B.u w B.u) :=
      congrArg (extendActualMiddleEnvelope F N n p s f) hs.symm
    _ = _ := (extendActualMiddleEnvelope_homogeneousCell F α hi N n p e f B.u w B.u).trans
      (actualNormalizedSlotValue_unit N p s (f s w))

#print axioms actualHomogeneousSourceCell_twistRead
#print axioms extendActualMiddleEnvelope_unitRead
end HigherReconstruction.Characteristic.DiagonalBar
