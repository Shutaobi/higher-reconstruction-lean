import HigherReconstruction.PaperJoins.Sec031ActualAllSideStrictDROmegaLinesRecognition
import HigherReconstruction.PaperJoins.Sec031ActualNativeSourceAndEvenDRLines

/-! All the original DR recognition data are supplied by the actual
completed polynomial-form models and their already verified maps. The
only remaining external statement is the pi-zero part of DR Theorem
2.2 on these specified genuine maps, with the exact filtered hypotheses.
No existential presentation, new vertices, component oracle on abstract
cochains, or global inverse is an input to the paper-level consequence. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.DiagonalTower (Quasi)
open DR.Simplicial
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {W : ℕ} (o : Weight.Labels I)

def nativeSourceModel31 : Model (DR.weighted k o W) (polyMC k o W) :=
  DR.Simplicial.vectors (nativeSourcePoints31 o) (nativeSourceLines31 o)

def nativeTargetModel31 (P : Palette k I) (W : ℕ) :
    Model (DR.arrays P .even (W:ℤ)) (hochMC P W) :=
  DR.Simplicial.hochschild (nativeTargetPoints31 P W) (nativeTargetLines31 P)

def nativeActualTaylorRecognition31 (T : Series P W) (hs : Swap T) (hc : Core T o) :
    ActualMCArrowRecognition31 (S:=DR.weighted k o W)
      (T:=DR.arrays P .even (W:ℤ)) (DR.push T hs hc) :=
  ⟨polyMC k o W,hochMC P W,nativeSourceModel31 o,nativeTargetModel31 P W,
    mcMap o T hs hc,nativeNonlinearVertexMap31 o T hs hc⟩

/-- Precisely the two DR applications in the paper, on the actual
constructed completed simplicial maps. Only their induced bijections of
connected-component sets are imported from DR2.2. -/
structure ActualNativeDRPiZeroInput31 (k I : Type) [Field k] [CharZero k]
    [DecidableEq I] [Fintype I] : Prop where
  strict : ∀ (P : Palette k I) (j l : Side) (M : ℤ) (R : Module.End k (Arrays P))
    (D : DRData P j l M R),
    (∀ r : ℤ, 1 ≤ r → Quasi (_root_.HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.strict (D.linear r))) →
      Function.Bijective (actualSimplicialComponents31 (actualSideStrictMCMap31 D))
  taylor : ∀ (P : Palette k I) (o : Weight.Labels I) (W : ℕ)
    (T : Series P W) (hs : Swap T) (hc : Core T o), Every T →
      Function.Bijective (actualSimplicialComponents31 (mcMap o T hs hc))

/-- The old existential recognition data are now constructed internally,
rather than being part of the named external DR theorem input. -/
theorem actualNativeDRPiZeroWitness31 (h : ActualNativeDRPiZeroInput31 k I) :
    ActualDRPiZero31 k I := by
  intro S T g i
  cases i with
  | linear P j l M R D every =>
      let a := actualStrictRecognition31 D
      exact ⟨⟨a.src,a.tgt,a.s,a.t,a.f,h.strict P j l M R D every,a.vertex⟩⟩
  | taylor P o W _source _target T hs hc every =>
      let a := nativeActualTaylorRecognition31 o T hs hc
      exact ⟨⟨a.src,a.tgt,a.s,a.t,a.f,h.taylor P o W T hs hc every,a.vertex⟩⟩

theorem actualNativeDRPiZeroConsumes31 (h : ActualNativeDRPiZeroInput31 k I) :
    DRComponentInput k I ∧ ∀ (P : Palette k I) (o : Weight.Labels I) (W : ℕ), DR22 P o W :=
  consumeActualDRPiZero31 (actualNativeDRPiZeroWitness31 h)

#print axioms nativeActualTaylorRecognition31
#print axioms actualNativeDRPiZeroWitness31
#print axioms actualNativeDRPiZeroConsumes31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
