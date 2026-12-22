import HigherReconstruction.HHCellCut

/-!
# Detection of a cocycle modulo boundaries on finitely many elements

We use the unsigned primitive f = gδ. Restoring the conventional sign
in the Hom differential only rescales this primitive by ±1. Detection
imposes no independence assumption on the finite set.
-/
namespace HigherReconstruction.HHCells
open HHBarMap HHArityCone BarCoderivation BarDesuspension BarTriangular
noncomputable section
universe u
variable {k A R Q X Y S T : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {M : Model k A R} {P : DGSide M Q}

variable (V : Target P X) (W : RightAct k R T) (p : ℤ)
def LinearAt (f : X →ₗ[k] T) : Prop :=
  (∀ x q, f (V.action.act q x) = W.act (P.π q) (f x)) ∧
  ∀ i, i ≠ -p → ∀ x ∈ V.weight i, f x = 0

def Detects (s : Finset X) : Prop :=
  ∀ f : X →ₗ[k] T, LinearAt V W p f → (∀ x, f (V.δ x) = 0) →
      (∀ x ∈ s, f x = 0) →
    ∃ g : X →ₗ[k] T, LinearAt V W (p-1) g ∧ ∀ x, g (V.δ x) = f x

def Detected : Prop := ∃ s : Finset X, Detects V W p s

theorem tail_killed (f : X →ₗ[k] T) (hf : LinearAt V W p f)
    (hfδ : ∀ x, f (V.δ x) = 0) : small V (-p) ≤ LinearMap.ker f := by
  apply sup_le
  · apply tail_le
    intro i hi x hx
    exact hf.2 i (ne_of_lt hi) x hx
  · rintro _ ⟨x,_,rfl⟩
    exact hfδ x

theorem detects_nil (sep : Separated V) (ex : ExactFrom V (-p))
    (kp : V.KProjective) : Detects V W p ∅ := by
  intro f hf hfδ _
  obtain ⟨g,hg,e⟩ := cut_null V (-p) sep ex kp
  let l := (small V (-p)).liftQ f (tail_killed V W p f hf hfδ)
  have proj (x : X) : l (project V (-p) x) = f x := rfl
  have kill (z : Cut V (-p)) : l ((cut V (-p)).δ z) = 0 := by
    obtain ⟨x,rfl⟩ := rep V (-p) z
    exact hfδ x
  have act (z : Cut V (-p)) (q : Q) :
      l ((cut V (-p)).action.act q z) = W.act (P.π q) (l z) := by
    obtain ⟨x,rfl⟩ := rep V (-p) z
    exact hf.1 x q
  refine ⟨l.comp g, ⟨?_,?_⟩, ?_⟩
  · intro x q
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hg.1,act]
  · intro i hi x hx
    obtain ⟨y,hy,ey⟩ := hg.2 i x hx
    rw [LinearMap.comp_apply,← ey,proj]
    exact hf.2 _ (by omega) y hy
  · intro x
    have h := congrArg l (e x)
    rw [map_add,kill,zero_add,proj] at h
    exact h

end
end HigherReconstruction.HHCells
