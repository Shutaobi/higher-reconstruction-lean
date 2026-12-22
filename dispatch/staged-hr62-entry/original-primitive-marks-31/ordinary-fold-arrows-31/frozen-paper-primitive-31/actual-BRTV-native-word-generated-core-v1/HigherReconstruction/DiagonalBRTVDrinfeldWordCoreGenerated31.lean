import HigherReconstruction.DiagonalBRTVDrinfeldWordCoreModel31

/-! Every arrow of the constructed core is actually generated, with no
carrier premise. The witnesses are read through the original inclusion. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
open DiagonalTower (Cochain Chain)
open DiagonalWeights (twist)
universe u v w t
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31.{u,v,w,t} L Acy)

theorem wordCoreLiftGenerated31 {A B : X} {n : ℤ} {x : (Q.dg.hom A B).X n}
    (h : Q.ActualWordGenerated31 n x) :
    ∃ z : (Q.wordCoreModel31.dg.hom A B).X n,
      Q.wordCoreModel31.ActualWordGenerated31 n z ∧
        (Q.wordCoreInclusion31.map A B).app n z = x := by
  induction h with
  | source A B n x =>
    exact ⟨(Q.wordCoreModel31.ingress.map A B).app n x, .source A B n x, rfl⟩
  | epsilon A h =>
    exact ⟨Q.wordCoreModel31.epsilon A h, .epsilon A h, rfl⟩
  | zero A B n =>
    exact ⟨0, .zero A B n, rfl⟩
  | @add A B n x y _ _ h₁ h₂ =>
    obtain ⟨x', hx', ex⟩ := h₁
    obtain ⟨y', hy', ey⟩ := h₂
    exact ⟨x'+y', .add hx' hy', congrArg₂ (·+·) ex ey⟩
  | @smul a A B n x _ h₁ =>
    obtain ⟨x', hx', ex⟩ := h₁
    exact ⟨a • x', .smul a hx', congrArg (a • ·) ex⟩
  | @comp A B C p q n e x y _ _ h₁ h₂ =>
    obtain ⟨x', hx', ex⟩ := h₁
    obtain ⟨y', hy', ey⟩ := h₂
    exact ⟨Q.wordCoreModel31.dg.m e x' y', .comp e hx' hy',
      congrArg₂ (fun a b => Q.dg.m e a b) ex ey⟩

theorem wordCoreModel_spanned31 : Q.wordCoreModel31.ActuallyWordSpanned31 := by
  intro A B n x
  have hx : Q.ActualWordGenerated31 n x.val := x.property
  obtain ⟨z,hz,he⟩ := Q.wordCoreLiftGenerated31 hx
  have hz' : z = x := Subtype.ext he
  exact hz' ▸ hz

#print axioms wordCoreLiftGenerated31
#print axioms wordCoreModel_spanned31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
