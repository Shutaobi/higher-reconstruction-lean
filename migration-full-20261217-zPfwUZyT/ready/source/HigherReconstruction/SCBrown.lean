import HigherReconstruction.SCNormalize
import HigherReconstruction.SCOrbit

/-!
# The Brown–Wemyss list as algebra isomorphisms, before any normalization
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

open Ordinary

def Listed (k R : Type) [Field k] [Ring R] [Algebra k R] : Prop :=
  (∃ m, 2 ≤ m ∧ Nonempty (R ≃ₐ[k] JacRing (bare (rawOdd k m)))) ∨
  Nonempty (R ≃ₐ[k] JacRing (bare (plain k))) ∨
  Nonempty (R ≃ₐ[k] JacRing (bare (rawCubic k))) ∨
  Nonempty (R ≃ₐ[k] JacRing (bare (sq k)))

variable {R : Type} [Ring R] [Algebra k R] [CharZero k]

theorem listed_reference (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (h : Listed k R) :
    ∃ (L : Type) (_ : Fintype L) (u : Free k L), Recognized u ∧
      Nonempty (R ≃ₐ[k] JacRing (bare u)) := by
  obtain ⟨o,p,c,l⟩ := four ch nul
  unfold Listed at h
  rcases h with ⟨m,hm,⟨φ⟩⟩ | h₁ | h₂ | h₃
  · obtain ⟨hr,e⟩ := odd_reindex k m hm
    rw [e] at φ
    exact ⟨A,inferInstance,odd k (m-1),o _ hr,⟨φ⟩⟩
  · exact ⟨A,inferInstance,plain k,p,h₁⟩
  · obtain ⟨φ⟩ := h₂
    obtain ⟨g⟩ := right_quotient (normalize_cubic nul)
    exact ⟨A,inferInstance,cubic k,c,⟨φ.trans g⟩⟩
  · obtain ⟨φ⟩ := h₃
    exact ⟨Unit,inferInstance,0,l,⟨(φ.trans (square_line k)).trans (zeroQuotient k Unit)⟩⟩

theorem listed_zigzag (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (h : Listed k R) {S T : DG k} (p : Extension.Model S) (q : Extension.Model T)
    (φ : (Coh.algebra S).carrier.T ≃ₐ[k] R)
    (ψ : (Coh.algebra T).carrier.T ≃ₐ[k] R) : Nonempty (DG.Zigzag S T) := by
  obtain ⟨L,fin,u,hu,⟨e⟩⟩ := listed_reference ch nul h
  letI := fin
  exact zigzag hu p q (φ.trans e) (ψ.trans e)

#print axioms listed_reference
#print axioms listed_zigzag
end HigherReconstruction.PCDual.GZ.Jacobi.Single
