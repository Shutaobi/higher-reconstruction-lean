import HigherReconstruction.PeifferCountRectangularMatrix21
import HigherReconstruction.DiagonalBRTVLiteralSignedRetractRows21

/-! Over every subfield containing one countable coefficient set,
lift the exact five original matrices and their common potential.
Reflect the signed equations through the injective power-series map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2.LiteralSignedRetractRows21
open ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k] [Finite I] {S T : Shape}

theorem cover_valid21 {q : LiteralSignedRetractRows21 (MvPowerSeries I k) S T}
    {F : MvPowerSeries I k} {n : ℤ} (h : q.Valid F n) :
    Cover (fun L : Subfield k => ∃ (f : MvPowerSeries I L)
      (r : LiteralSignedRetractRows21 (MvPowerSeries I L) S T),
        MvPowerSeries.map L.subtype f = F ∧
        r.changeCoeffs21 (MvPowerSeries.map L.subtype) = q ∧ r.Valid f n) := by
  obtain ⟨DL,DR,i,p,H⟩ := q
  apply Cover.imp ((Cover.series F).both ((Cover.rectangularMatrix21 DL).both
    ((Cover.rectangularMatrix21 DR).both ((Cover.rectangularMatrix21 i).both
      ((Cover.rectangularMatrix21 p).both (Cover.rectangularMatrix21 H))))))
  intro L
  rintro ⟨⟨f,hf⟩,⟨dl,hdl⟩,⟨dr,hdr⟩,⟨j,hj⟩,⟨p',hp⟩,⟨H',hH⟩⟩
  let g := MvPowerSeries.map (σ:=I) L.subtype
  let r : LiteralSignedRetractRows21 (MvPowerSeries I L) S T := ⟨dl,dr,j,p',H'⟩
  have hr : r.changeCoeffs21 g = ⟨DL,DR,i,p,H⟩ := by
    change (⟨dl.map g,dr.map g,j.map g,p'.map g,H'.map g⟩ :
      LiteralSignedRetractRows21 (MvPowerSeries I k) S T) = ⟨DL,DR,i,p,H⟩
    rw [hdl,hdr,hj,hp,hH]
  have hv : (r.changeCoeffs21 g).Valid (g f) n := by
    rw [hr,hf]
    exact h
  exact ⟨f,r,hf,hr,valid_of_changeCoeffs21 g (series_injective L.subtype) hv⟩

#print axioms cover_valid21
end HigherReconstruction.PointRecovery.Morita.Z2.LiteralSignedRetractRows21
end
