import HigherReconstruction.HR67OriginalRawEndpointCycleLift
import HigherReconstruction.HR67OriginalPCChangeNoHCoh

/-! The actual ordinary adjoined path for one backward Raw edge.
Its three H⁰ arrows are the original inclusion, original changed
map, and original inclusion, in their actual orientations. -/
noncomputable section
namespace HigherReconstruction.PCDual.Unbounded.Raw
open CompletedFiltration PCTensor Ordinary GZ.Jacobi
universe u
variable {k : Type u} [Field k] {S T : PC k}
    (f : (forget S).data.Hom (forget T).data)

theorem originalSingleBackwardRaw_adjoin_shape :
    Zigzag.adjoin (S:=S) (U:=T) (.bwd (.nil (forget S)) f) =
      .fwd (.bwd (.bwd (.nil S.adjoin) (endmap S).after) f.change.after) (endmap T).after := by
  simp only [Zigzag.adjoin, Zigzag.truncated, Zigzag.extend, PC.ChainOf.after]

theorem originalSingleBackwardRaw_noH_class (x : OriginalEndpointZeroCycle T) :
    Coh.along (Zigzag.adjoin (S:=S) (U:=T) (.bwd (.nil (forget S)) f))
        (Coh.classOf S.adjoin (originalPCNoHCycle S ((wholeMap f.f).cycles 0 x))) =
      Coh.classOf T.adjoin (originalPCNoHCycle T x) := by
  let x₀ := originalRawEndpointCycleLift T x
  let y₀ := (wholeMap f.change.hom.f).cycles 0 x₀
  let y : OriginalEndpointZeroCycle S := (wholeMap f.f).cycles 0 x
  let xs : Coh.H S.adjoin := Coh.classOf S.adjoin (originalPCNoHCycle S y)
  let ys : Coh.H (forget S).negative.adjoin :=
    Coh.classOf (forget S).negative.adjoin (originalPCNoHCycle (forget S).negative y₀)
  let yt : Coh.H (forget T).negative.adjoin :=
    Coh.classOf (forget T).negative.adjoin (originalPCNoHCycle (forget T).negative x₀)
  let xt : Coh.H T.adjoin := Coh.classOf T.adjoin (originalPCNoHCycle T x)
  let Eₛ := Coh.arrow (endmap S).after
  let E := Coh.arrow f.change.after
  let Eₜ := Coh.arrow (endmap T).after
  have hs : Eₛ ys = xs :=
    (PC.Change.after_originalPCNoH_class (endmap S) y₀).trans
      (congrArg (fun z : OriginalEndpointZeroCycle S =>
        Coh.classOf S.adjoin (originalPCNoHCycle S z)) (originalRawBackwardCycleLift_read f x))
  have hE : E yt = ys := PC.Change.after_originalPCNoH_class f.change x₀
  have ht : Eₜ yt = xt :=
    (PC.Change.after_originalPCNoH_class (endmap T) x₀).trans
      (congrArg (fun z : OriginalEndpointZeroCycle T =>
        Coh.classOf T.adjoin (originalPCNoHCycle T z)) (originalRawEndpointCycleLift_read T x))
  have hs' : Eₛ.symm xs = ys := (congrArg Eₛ.symm hs.symm).trans (Eₛ.symm_apply_apply ys)
  have hE' : E.symm ys = yt := (congrArg E.symm hE.symm).trans (E.symm_apply_apply yt)
  change Coh.along (Zigzag.adjoin (S:=S) (U:=T) (.bwd (.nil (forget S)) f)) xs = xt
  rw [originalSingleBackwardRaw_adjoin_shape]
  simp only [Coh.along, AlgEquiv.trans_apply, AlgEquiv.refl_apply]
  exact (congrArg (fun v => Eₜ (E.symm v)) hs').trans ((congrArg Eₜ hE').trans ht)

#print axioms originalSingleBackwardRaw_adjoin_shape
#print axioms originalSingleBackwardRaw_noH_class
end HigherReconstruction.PCDual.Unbounded.Raw
end
