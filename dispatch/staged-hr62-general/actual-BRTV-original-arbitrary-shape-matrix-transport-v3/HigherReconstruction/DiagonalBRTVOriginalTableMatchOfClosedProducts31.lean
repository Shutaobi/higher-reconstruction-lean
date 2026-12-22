import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! Package two exact ordinary closed products as a Match before
specializing the original large matrix model. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}

def originalMatchOfClosedProducts31 (L : Table.{u,v,w} k S) {A B : S}
    (f : L.ZMap A B 0) (g : L.ZMap B A 0)
    (gf : L.zcomp (zero_add (0:ℤ)) g f = ⟨L.id A,L.closed A⟩)
    (fg : L.zcomp (zero_add (0:ℤ)) f g = ⟨L.id B,L.closed B⟩) : L.Match A B where
  f := f
  g := g
  gf := (L.comp_cls (zero_add (0:ℤ)) g f).trans (congrArg (fun x : L.ZMap A A 0 => degreeZero x) gf)
  fg := (L.comp_cls (zero_add (0:ℤ)) f g).trans (congrArg (fun x : L.ZMap B B 0 => degreeZero x) fg)

#print axioms originalMatchOfClosedProducts31
end HigherReconstruction.PointRecovery.Morita.Table
end
