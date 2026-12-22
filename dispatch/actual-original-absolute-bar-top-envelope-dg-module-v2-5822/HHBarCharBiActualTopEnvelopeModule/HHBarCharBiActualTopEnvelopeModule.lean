import HigherReconstruction.HHBarCharBiActualTopEnvelopeAction

/-! Leibniz for the original fixed-length quotient. The differential
reads the old differential on an included top cell, not on all words. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open DiagonalTower DiagonalDGA DiagonalTensor DiagonalRight DiagonalOrdinary
  DiagonalWeights FormalDiagonalHessian

universe u v
variable {k : Type u} {A I : Type v} [Field k] [Fintype I] {g : A → ℤ}
variable {D : RawDG k g} {B : DiagonalDGA.Algebra.{u,max u v} k}

theorem actualTopLength_d_read (D : RawDG k g) (n : ℕ) (q : ℤ)
    (z : (actualTopLengthComplex D n).X q) :
    (actualTopLengthComplex D n).d q z =
      actualTopLengthRead D n (q+1) ((bar D).d q (actualTopLengthIncl D n q z)) :=
  Subtype.ext rfl

variable (F : Frame D B) {b : I → P k I}
variable (α : Morphism (RingHom.id k) B (ordinaryAlgebra b))
variable (hi : ∀ q, Function.Injective (α.f.app q))

theorem actualTopLengthRead_envelopeAction (n : ℕ) {q r t : ℤ} (e : q+r=t)
    (v : (total B.c B.c).X r) (z : (bar D).X q) :
    actualTopLengthRead D n t ((F.bi.asModule α hi).act (X:=()) (Y:=()) q r t e v z) =
      actualTopEnvelopeAct F α hi n e v (actualTopLengthRead D n q z) := by
  have h := congrArg (actualTopLengthRead D n t) (actualTopRead_act F α hi n e v z)
  rw [actualTopLengthRead_incl] at h
  exact h

theorem actualTopEnvelopeAct_unit (n : ℕ) (q : ℤ) (z : (actualTopLengthComplex D n).X q) :
    actualTopEnvelopeAct F α hi n (add_zero q) (enveloped α hi).u z = z := by
  change actualTopLengthRead D n q ((F.bi.asModule α hi).act (X:=()) (Y:=()) q 0 q
    (add_zero q) ((enveloped α hi).source.unit ()) (actualTopLengthIncl D n q z)) = z
  exact (congrArg (actualTopLengthRead D n q)
    ((F.bi.asModule α hi).unital () q (actualTopLengthIncl D n q z))).trans
    (actualTopLengthRead_incl D n q z)

theorem actualTopEnvelopeAct_leibniz (n : ℕ) (q r : ℤ)
    (z : (actualTopLengthComplex D n).X q) (v : (total B.c B.c).X r) :
    (actualTopLengthComplex D n).d (q+r) (actualTopEnvelopeAct F α hi n rfl v z) =
      actualTopEnvelopeAct F α hi n (show (q+1)+r=q+r+1 by omega) v
        ((actualTopLengthComplex D n).d q z) +
      twist q (actualTopEnvelopeAct F α hi n (show q+(r+1)=q+r+1 by omega)
        ((enveloped α hi).c.d r v) z) := by
  let M := F.bi.asModule α hi
  let z' : (bar D).X q := actualTopLengthIncl D n q z
  have hOld :
      (bar D).d (q+r) (M.act (X:=()) (Y:=()) q r (q+r) rfl v z') =
      M.act (X:=()) (Y:=()) (q+1) r (q+r+1) (by omega) v ((bar D).d q z') +
        twist q (M.act (X:=()) (Y:=()) q (r+1) (q+r+1) (by omega)
          ((enveloped α hi).c.d r v) z') :=
    act_d (X:=()) (Y:=()) M (n:=q) (q:=r) (t:=q+r) rfl z' v
  calc
    _ = actualTopLengthRead D n (q+r+1)
        ((bar D).d (q+r) (M.act (X:=()) (Y:=()) q r (q+r) rfl v z')) := by
      rw [actualTopLength_d_read,actualTopEnvelopeAct_incl]
    _ = _ := by
      rw [hOld,map_add,twist_map]
      simp only [M,z',actualTopLengthRead_envelopeAction,← actualTopLength_d_read,
        actualTopLengthRead_incl]

def actualTopEnvelopeModule (n : ℕ) : ModuleR (enveloped α hi).source where
  c _ := actualTopLengthComplex D n
  act _ _ _ e := actualTopEnvelopeAct F α hi n e
  unital _ q z := actualTopEnvelopeAct_unit F α hi n q z
  assoc _ _ _ z v w := actualTopEnvelopeAct_product F α hi n z v w
  leibniz q r z v := actualTopEnvelopeAct_leibniz F α hi n q r z v

#print axioms actualTopLength_d_read
#print axioms actualTopEnvelopeAct_leibniz
#print axioms actualTopEnvelopeModule
end HigherReconstruction.Characteristic.DiagonalBar
