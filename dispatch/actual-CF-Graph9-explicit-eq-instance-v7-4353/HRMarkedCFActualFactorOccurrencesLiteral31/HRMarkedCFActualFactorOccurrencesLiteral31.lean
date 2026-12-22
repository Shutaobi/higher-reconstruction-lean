import HigherReconstruction.HRMarkedCFActualFactorOccurrences31

/-! Fix the same supplied DecidableEq I used by the original graph
Choices filter. The count of the factor fibres is independent of that
decider, but the printed Choices expressions need not reduce to the
same Finsets under a different classical equality decision. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {I : Type} [Fintype I] [eqI : DecidableEq I] {b m : ℕ}

def cfActualGraphColourFibreLiteral31 (G : Graph b m) (c : Colour b m I)
    (q : Fin (b+1)) (r : Option I) :
    {i : Slot b m // G.src i = q ∧ c i = r} ≃ ↥(@Motion.Stokes.Configuration.fibre I eqI b m G c q r) where
  toFun i := ⟨i.val,by
    simpa [Motion.Stokes.Configuration.fibre,Motion.Stokes.Configuration.outgoing] using i.property⟩
  invFun i := ⟨i.val,by
    have hi : i.val ∈ (Motion.Stokes.Configuration.outgoing G q).filter (fun e => c e = r) :=
      i.property
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hi
    have ha' : i.val ∈ (Finset.univ : Finset (Slot b m)).filter (fun e => G.src e = q) := ha
    exact ⟨(Finset.mem_filter.mp ha').2,hb⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cfActualFactorOccurrences_graphLiteral31 (G : Graph b m) (c : Colour b m I) :
    cfActualFactorOccurrences31 (Factor.graph G) c =
      Fintype.card (Motion.Stokes.Configuration.Choices G c) := by
  unfold cfActualFactorOccurrences31 Motion.Stokes.Configuration.Choices
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  rw [Fintype.card_perm]
  apply congrArg Nat.factorial
  let classicalEq : DecidableEq I := fun x y => Classical.propDecidable (x=y)
  let p : (Factor.graph G).Axis → Prop :=
    fun i => ((Factor.graph G).edge i).1 = q ∧ c i = r
  let cp : DecidablePred p := fun i =>
    @instDecidableAnd _ _
      (instDecidableEqFin (b+1) ((Factor.graph G).edge i).1 q)
      (@Option.instDecidableEq I classicalEq (c i) r)
  let left : Fintype {i : (Factor.graph G).Axis // p i} :=
    @Subtype.fintype _ p cp (Factor.graph G).instFintypeAxis
  let right : Fintype ↥(@Motion.Stokes.Configuration.fibre I eqI b m G c q r) := inferInstance
  exact @Fintype.card_congr _ _ left right (cfActualGraphColourFibreLiteral31 (eqI:=eqI) G c q r)

#print axioms cfActualGraphColourFibreLiteral31
#print axioms cfActualFactorOccurrences_graphLiteral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
