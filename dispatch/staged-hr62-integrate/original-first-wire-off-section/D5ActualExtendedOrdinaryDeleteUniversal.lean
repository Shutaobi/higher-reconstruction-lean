import D5ActualExtendedOrdinaryDeleteDiagram
import HigherReconstruction.FRPresent

/-! Ordinary finite presentation after deleting the affine vertex:
the marked extended universal lift and zero padding are mutual
tests on every target algebra. No completed uniqueness is inferred. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
open HigherReconstruction.BalancedModel
universe u
variable {R B : Type u} [CommRing R] [Ring B] [Algebra R B] {b : Weyl.Vec R}

theorem ordinaryDeleted_presented (D : Extended b B) (universal : Universal D) :
    Presented D.ordinaryDeletedDiagram := by
  refine ⟨D.ordinaryDeleted_full, ?_⟩
  intro S _ _ H full
  let H₊ := pad H full
  obtain ⟨f, hf, unique⟩ := universal H₊
  have he : f (D.E none) = 0 := hf.1 none
  let f₀ := deletingQuotientLift (D.E none) f he
  have f₀_read (z : B) : f₀ (D.ordinaryDeleteMap z) = f z :=
    AlgHom.congr_fun (deletingQuotientLift_reads (D.E none) f he) z
  refine ⟨f₀, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact (f₀_read (D.E (some i))).trans (hf.1 (some i))
  · intro a
    exact (f₀_read (D.X a)).trans (hf.2.1 a)
  · intro g hg
    have h_ext : ∀ i, (g.comp D.ordinaryDeleteMap) (D.E i) = H₊.E i := by
      intro i
      cases i with
      | none =>
        change g (D.ordinaryDeleteMap (D.E none)) = 0
        rw [D.ordinaryDeleteMap_free, map_zero]
      | some i => exact hg.1 i
    have h_U : (g.comp D.ordinaryDeleteMap) D.U = H₊.U := by
      change g (D.ordinaryDeleteMap D.U) = 0
      rw [D.ordinaryDeleteMap_U, map_zero]
    have h_Z : (g.comp D.ordinaryDeleteMap) D.Z = H₊.Z := by
      change g (D.ordinaryDeleteMap D.Z) = 0
      rw [D.ordinaryDeleteMap_Z, map_zero]
    exact deletingQuotientLift_unique (D.E none) f he g
      (unique (g.comp D.ordinaryDeleteMap) ⟨h_ext, hg.2, h_U, h_Z⟩)

#print axioms ordinaryDeleted_presented
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.Extended
end
