import HigherReconstruction.DiagonalSection31CFOriginalLabelledOpenForget31
import Mathlib.Data.Real.Basic

/-! The labels of Kontsevich's published doubled configuration are the
aerial labels, their conjugate labels, and the unchanged ground labels.
These are raw coordinates on the original open configurations. The two
injections below use the source and target order of the native forgetting
maps. See Kontsevich, Deformation quantization, final version §5.1. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle

abbrev CFDoubleLabels31 (b m : ℕ) := Fin (b+1) ⊕ (Fin (b+1) ⊕ Fin m)

variable {b m c n : ℕ}

def cf31DoubleOpenPoint (U : CFConfPlus31 ℝ b m) : CFDoubleLabels31 b m → ℝ × ℝ
  | .inl i => U.air i
  | .inr (.inl i) => bar (U.air i)
  | .inr (.inr j) => (U.real j, 0)

def cf31DoubleOpenLabelMap (a : Fin (c+1) → Fin (b+1)) (g : Fin n → Fin m) :
    CFDoubleLabels31 c n → CFDoubleLabels31 b m :=
  Sum.map a (Sum.map a g)

private theorem cf31SumMap_injective {A B C D : Type} {f : A → B} {g : C → D}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (Sum.map f g) := by
  intro x y h
  cases x <;> cases y
  · exact congrArg Sum.inl (hf (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (hg (Sum.inr.inj h))

def cf31DoubleAerialOpenLabels (G : Graph b m) (e : Slot b m) (j : Fin (b+1)) :
    CFDoubleLabels31 1 0 → CFDoubleLabels31 b m :=
  cf31DoubleOpenLabelMap
    (Fin.cases (G.src e) (fun _ : Fin 1 => j)) (fun i : Fin 0 => Fin.elim0 i)

def cf31DoubleGroundOpenLabels (G : Graph b m) (e : Slot b m) (j : Fin m) :
    CFDoubleLabels31 0 1 → CFDoubleLabels31 b m :=
  cf31DoubleOpenLabelMap (fun _ : Fin 1 => G.src e) (fun _ : Fin 1 => j)

theorem cf31DoubleAerialOpenLabels_injective (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) :
    Function.Injective (cf31DoubleAerialOpenLabels G e j) := by
  have hj : j ≠ G.src e := by
    intro eq
    exact G.proper e (h.trans (congrArg (fun i : Fin (b+1) => (Sum.inl i : Vertex b m)) eq))
  have ha : Function.Injective (Fin.cases (G.src e) (fun _ : Fin 1 => j)) := by
    intro u v h'
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim (hj h'.symm)
    · exact False.elim (hj h')
    · rfl
  have hg : Function.Injective (fun i : Fin 0 => (Fin.elim0 i : Fin m)) := by
    intro i
    exact Fin.elim0 i
  exact cf31SumMap_injective ha (cf31SumMap_injective ha hg)

theorem cf31DoubleGroundOpenLabels_injective (G : Graph b m) (e : Slot b m) (j : Fin m) :
    Function.Injective (cf31DoubleGroundOpenLabels G e j) := by
  have ha : Function.Injective (fun _ : Fin 1 => G.src e) := by
    intro i l _
    exact Fin.ext (by omega)
  have hg : Function.Injective (fun _ : Fin 1 => j) := by
    intro i l _
    exact Fin.ext (by omega)
  exact cf31SumMap_injective ha (cf31SumMap_injective ha hg)

theorem cf31DoubleAerialOpenPoint_read (G : Graph b m) (e : Slot b m)
    (j : Fin (b+1)) (h : G.dst e = Sum.inl j) (U : CFConfPlus31 ℝ b m)
    (p : CFDoubleLabels31 1 0) :
    cf31DoubleOpenPoint (cf31ForgetAerialConfig G e j h U) p =
      cf31DoubleOpenPoint U (cf31DoubleAerialOpenLabels G e j p) := by
  rcases p with i | p
  · fin_cases i <;> rfl
  · rcases p with i | j'
    · fin_cases i <;> rfl
    · exact Fin.elim0 j'

theorem cf31DoubleGroundOpenPoint_read (G : Graph b m) (e : Slot b m)
    (j : Fin m) (U : CFConfPlus31 ℝ b m) (p : CFDoubleLabels31 0 1) :
    cf31DoubleOpenPoint (cf31ForgetGroundConfig G e j U) p =
      cf31DoubleOpenPoint U (cf31DoubleGroundOpenLabels G e j p) := by
  rcases p with i | p
  · rfl
  · rcases p with i | j'
    · rfl
    · rfl

#print axioms cf31DoubleAerialOpenLabels_injective
#print axioms cf31DoubleGroundOpenLabels_injective
#print axioms cf31DoubleAerialOpenPoint_read
#print axioms cf31DoubleGroundOpenPoint_read
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
