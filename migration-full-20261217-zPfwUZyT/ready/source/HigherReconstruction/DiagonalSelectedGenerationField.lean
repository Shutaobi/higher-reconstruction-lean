import HigherReconstruction.DiagonalSelectedTwoGeneration
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} [Countable A] {N : ℕ}
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 130000

theorem cover_matrix (x : Mat k A N) :
    Cover (fun L : Subfield k => ∃ y, matrixChange L.subtype y = x) := by
  refine Cover.imp (Cover.all (P:=fun i : Fin N × Fin N => fun L : Subfield k =>
    ∃ y, rowChange L.subtype A y = x i.1 i.2) (fun i => Cover.rows (x i.1 i.2))) ?_
  intro L q
  choose y hy using q
  exact ⟨fun i j => y (i,j),funext fun i => funext fun j => hy (i,j)⟩

namespace TwoGeneration
variable (B : TwoGeneration k A N)

theorem cover : Cover (fun L : Subfield k => ∃ B₀ : TwoGeneration L A N, B₀.change L.subtype = B) := by
  refine Cover.imp (
    (Cover.all (P:=fun a : Fin 4 => fun L : Subfield k =>
        ∃ δ, matrixChange L.subtype δ = B.twist a) (fun a => cover_matrix (B.twist a))).both
    ((cover_matrix B.e).both ((cover_matrix B.t).both
      ((cover_matrix B.inT).both ((cover_matrix B.outT).both ((cover_matrix B.homT).both
      ((cover_matrix B.inE).both ((cover_matrix B.outE).both (cover_matrix B.homE))))))))) ?_
  rintro L ⟨d,⟨e,he⟩,⟨t,ht⟩,⟨i,hi⟩,⟨o,ho⟩,⟨h,hh⟩,⟨i',hi'⟩,⟨o',ho'⟩,⟨h',hh'⟩⟩
  choose δ hδ using d
  refine ⟨⟨δ,e,t,i,o,h,i',o',h'⟩,?_⟩
  cases B
  dsimp only [change]
  rw [show matrixChange L.subtype ∘ δ = _ from funext hδ,he,ht,hi,ho,hh,hi',ho',hh']

/-- Both finite witnesses descend over the same field as the actual
operation rows. The successor tuple, cell shifts, branch ranks and
individual Laurent/graded-basis labels are not varied. -/
theorem descend (m : Ops k A) (g : A → ℤ) (s : Fin N → ℤ)
    (hs : B.Valid m g s) :
    ∃ L : Subfield k, Countable L ∧ ∃ (m₀ : Ops L A) (B₀ : TwoGeneration L A N), ops L.subtype m₀ = m ∧
      B₀.change L.subtype = B ∧ B₀.Valid m₀ g s := by
  obtain ⟨L,hL,⟨m₀,hm⟩,⟨B₀,hB⟩⟩ := ((Cover.operations m).both B.cover).get
  refine ⟨L,hL,m₀,B₀,hm,hB,(B₀.change_valid L.subtype m₀ g s).mp ?_⟩
  rw [hm,hB]
  exact hs

theorem transport (m : Ops k A) (g : A → ℤ) (s : Fin N → ℤ)
    (hs : B.Valid m g s) (univ : Universal k h) :
    ∃ L : Subfield k, Countable L ∧ ∃ (f : L →+* h) (m₀ : Ops L A) (B₀ : TwoGeneration L A N), ops L.subtype m₀ = m ∧
      B₀.change L.subtype = B ∧ B₀.Valid m₀ g s ∧ (B₀.change f).Valid (ops f m₀) g s := by
  obtain ⟨L,hL,m₀,B₀,hm,hB,hd⟩ := B.descend m g s hs
  obtain ⟨f⟩ := univ L hL
  exact ⟨L,hL,f,m₀,B₀,hm,hB,hd,(B₀.change_valid f m₀ g s).mpr hd⟩

#print axioms cover_matrix
#print axioms cover
#print axioms descend
#print axioms transport
end TwoGeneration
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
