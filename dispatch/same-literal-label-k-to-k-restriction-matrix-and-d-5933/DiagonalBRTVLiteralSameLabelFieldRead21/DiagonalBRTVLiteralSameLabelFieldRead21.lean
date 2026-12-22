import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! At already identical literal labels over one coefficient ring, the
same matrix is the same degree slot before and after changing which
field is used to express the table. This read does not identify the
field module structures or change either label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K]
variable {A : Type w} [CommRing A] (φ : k →+* A) (ψ : K →+* A) {F : A}

def literalSameLabelFieldSlot21 (Q T : Label F) (n : ℤ)
    (x : ((literal φ F).dg.hom Q T).X n) :
    ((literal ψ F).dg.hom Q T).X n :=
  literalMatrixFromSlot31 ψ Q T n (literalMatrixToSlot31 φ Q T n x)

theorem literalSameLabelFieldSlot_grade21 (Q T : Label F) (n : ℤ)
    (x : ((literal φ F).dg.hom Q T).X n) :
    literalMatrixToSlot31 ψ Q T n (literalSameLabelFieldSlot21 φ ψ Q T n x) =
      literalMatrixToSlot31 φ Q T n x := rfl

theorem literalSameLabelFieldSlot_raw21 (Q T : Label F) (n : ℤ)
    (x : ((literal φ F).dg.hom Q T).X n) :
    raw ψ (q:=Q) (r:=T) (n:=n) (literalSameLabelFieldSlot21 φ ψ Q T n x) =
      raw φ (q:=Q) (r:=T) (n:=n) x :=
  (literalMatrixFromSlot_raw31 ψ Q T n (literalMatrixToSlot31 φ Q T n x)).trans
    (literalMatrixToSlot_val31 φ Q T n x)

theorem literalSameLabelFieldSlot_d21 (Q T : Label F) (n : ℤ)
    (x : ((literal φ F).dg.hom Q T).X n) :
    ((literal ψ F).dg.hom Q T).d n (literalSameLabelFieldSlot21 φ ψ Q T n x) =
      literalSameLabelFieldSlot21 φ ψ Q T (n+1) (((literal φ F).dg.hom Q T).d n x) := by
  apply literalMatrixRaw_injective31 ψ Q T (n+1)
  simp only [entry_d, literalSameLabelFieldSlot_raw21]

#print axioms literalSameLabelFieldSlot_grade21
#print axioms literalSameLabelFieldSlot_raw21
#print axioms literalSameLabelFieldSlot_d21
end HigherReconstruction.PointRecovery.Morita.Z2
end
