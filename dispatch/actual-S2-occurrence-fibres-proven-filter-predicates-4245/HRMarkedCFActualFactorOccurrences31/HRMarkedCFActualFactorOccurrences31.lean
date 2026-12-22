import HigherReconstruction.DiagonalAngularFaceParametricProduct
import HigherReconstruction.HHAngularCFColours

/-! Read literal source-colour multiplicities of the two genuine CF
factor types. For an actual graph this is the cardinality of the original
Choices (permutations only among arrows of the same source and colour).
For the zero-aerial two-ground factor this is the empty product, one. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
open scoped BigOperators Classical
variable {I : Type} [Fintype I] {a b m : ℕ}

def cfActualFactorOccurrences31 (T : Factor a m) (c : T.Axis → Option I) : ℕ :=
  ∏ q : Fin a, ∏ r : Option I,
    (Fintype.card {i : T.Axis // (T.edge i).1 = q ∧ c i = r}).factorial

def cfActualGraphColourFibre31 (G : Graph b m) (c : Colour b m I)
    (q : Fin (b+1)) (r : Option I) :
    {i : Slot b m // G.src i = q ∧ c i = r} ≃ ↥(Motion.Stokes.Configuration.fibre G c q r) where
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

theorem cfActualFactorOccurrences_graph31 (G : Graph b m) (c : Colour b m I) :
    cfActualFactorOccurrences31 (Factor.graph G) c =
      Fintype.card (Motion.Stokes.Configuration.Choices G c) := by
  unfold cfActualFactorOccurrences31 Motion.Stokes.Configuration.Choices
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl (fun q _ => ?_)
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  rw [Fintype.card_perm]
  exact congrArg Nat.factorial (Fintype.card_congr (cfActualGraphColourFibre31 G c q r))

theorem cfActualFactorOccurrences_ground31 (c : Factor.ground.Axis → Option I) :
    cfActualFactorOccurrences31 Factor.ground c = 1 := by
  simp [cfActualFactorOccurrences31]

#print axioms cfActualGraphColourFibre31
#print axioms cfActualFactorOccurrences_graph31
#print axioms cfActualFactorOccurrences_ground31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
