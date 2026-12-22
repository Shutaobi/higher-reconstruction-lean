import HigherReconstruction.DiagonalWalkActualStandardGradeAtMax31
import HigherReconstruction.DiagonalWalkActualStandardDenseAtMax31
import HigherReconstruction.DiagonalWalkActualBracketOfLowen31

/-! Assemble the same original Standard from the checked small-model,
graded/bracket and marked full-map slots. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk
universe u v
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000

def actualWalkStandard31
    (Ls : ∀ C : Category.{u,max u v,0} k, LiteralLowenMuLaw31 C.dg)
    (Ll : ∀ C : Category.{u,max u v,(max u v)+1} k, LiteralLowenMuLaw31 C.dg)
    (Ks : LiteralKellerSameSize31.{u,v,0} k)
    (Kl : LiteralKellerSameSize31.{u,v,(max u v)+1} k)
    (Ka : LiteralKellerAcrossRight31.{u,v,(max u v)+1} k)
    (Kd : LiteralKellerDense31.{u,v} k) : Standard.{u,v} k where
  panels := actualWalkPanelsAtMax31.{u,v,(max u v)+1}
    (fun C => actualWalkBracketOfLowen31 (Ls C))
    (fun C => actualWalkBracketOfLowen31 (Ll C)) Ks Kl Ka
  graded := actualWalkStandardGradeAtMax31.{u,v,(max u v)+1}
    (fun C => actualWalkBracketOfLowen31 (Ls C))
    (fun C => actualWalkBracketOfLowen31 (Ll C)) Ks Kl Ka
  bracket := actualWalkStandardBracketAtMax31.{u,v,(max u v)+1}
    (fun C => actualWalkBracketOfLowen31 (Ls C))
    (fun C => actualWalkBracketOfLowen31 (Ll C)) Ks Kl Ka
  dense := by
    intro A _ p φ K U F q h
    exact actualWalkStandardDenseAtMax31.{u,v}
      (fun C => actualWalkBracketOfLowen31 (Ls C))
      (fun C => actualWalkBracketOfLowen31 (Ll C)) Ks Kl Ka Kd φ K F q h

#print axioms actualWalkStandard31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
