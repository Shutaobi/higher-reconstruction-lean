import HigherReconstruction.DiagonalBRTVExactDrinfeldFreeModel31

/-! A concrete algebraic generation check for the literal Drinfeld model.
Existence of a strict extension does not enter the generating predicate.
Each homogeneous member is obtained from the actual ingress and the
same chosen epsilon by graded composition and k-linear operations. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
universe u v w
variable {k : Type u} [Field k] {X : Type w}
variable {L : Table.{u,v,w} k X} {Acy : X → Prop}
variable (Q : ExactDrinfeldFreeModel31 L Acy)

inductive ActualWordGenerated31 : ∀ {A B : X} (n : ℤ), (Q.dg.hom A B).X n → Prop where
  | source (A B : X) (n : ℤ) (x : (L.hom A B).X n) :
      ActualWordGenerated31 n ((Q.ingress.map A B).app n x)
  | epsilon (A : X) (h : Acy A) : ActualWordGenerated31 (-1) (Q.epsilon A h)
  | zero (A B : X) (n : ℤ) : ActualWordGenerated31 n (0 : (Q.dg.hom A B).X n)
  | add {A B : X} {n : ℤ} {x y : (Q.dg.hom A B).X n}
      (hx : ActualWordGenerated31 n x) (hy : ActualWordGenerated31 n y) :
      ActualWordGenerated31 n (x+y)
  | smul (c : k) {A B : X} {n : ℤ} {x : (Q.dg.hom A B).X n}
      (hx : ActualWordGenerated31 n x) : ActualWordGenerated31 n (c • x)
  | comp {A B C : X} {p q n : ℤ} (e : p+q=n)
      {x : (Q.dg.hom B C).X p} {y : (Q.dg.hom A B).X q}
      (hx : ActualWordGenerated31 p x) (hy : ActualWordGenerated31 q y) :
      ActualWordGenerated31 n (Q.dg.m e x y)

def ActuallyWordSpanned31 : Prop :=
  ∀ A B n (x : (Q.dg.hom A B).X n), Q.ActualWordGenerated31 n x

def actualWordSubmodule31 (A B : X) (n : ℤ) : Submodule k ((Q.dg.hom A B).X n) where
  carrier := {x | Q.ActualWordGenerated31 n x}
  zero_mem' := ActualWordGenerated31.zero A B n
  add_mem' hx hy := ActualWordGenerated31.add hx hy
  smul_mem' c _ hx := ActualWordGenerated31.smul c hx

theorem actuallyWordSpanned_of_span31
    (S : ∀ A B n, Set ((Q.dg.hom A B).X n))
    (hs : ∀ A B n x, x ∈ S A B n → Q.ActualWordGenerated31 n x)
    (hspan : ∀ A B n, Submodule.span k (S A B n) = ⊤) : Q.ActuallyWordSpanned31 := by
  intro A B n x
  have hle : Submodule.span k (S A B n) ≤ Q.actualWordSubmodule31 A B n :=
    Submodule.span_le.mpr (hs A B n)
  exact hle (by rw [hspan]; exact Submodule.mem_top)

#print axioms ActualWordGenerated31
#print axioms actualWordSubmodule31
#print axioms actuallyWordSpanned_of_span31
end HigherReconstruction.PointRecovery.Morita.Table.ExactDrinfeldFreeModel31
end
