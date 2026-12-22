import HigherReconstruction.DiagonalBRTVOriginalTableHZeroCategory31

/-! A zero identity in the same literal quotient has a degree -1
boundary representative, read directly from its precise cycle quotient. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cycles cls exacts)
open DiagonalEnriched
universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem originalHZero_literal_identZero_boundary31 (L : Table.{u,v,w} k S) (Q : S)
    (h : L.ident Q = 0) :
    ∃ H : (L.hom Q Q).X (-1), (L.hom Q Q).d (-1) H = L.id Q := by
  let D := L.hom Q Q
  let z : cycles D 0 := ⟨L.id Q,L.closed Q⟩
  have hz : cls D 0 z = 0 := h
  have he : z ∈ exacts D 0 := (Submodule.Quotient.mk_eq_zero (exacts D 0)).mp hz
  let x : D.X ((-1:ℤ)+1) := L.id Q
  have hx : x ∈ boundaries D ((-1:ℤ)+1) := he
  exact (boundary_at (D:=D) (n:=(-1:ℤ)) x).mp hx

#print axioms originalHZero_literal_identZero_boundary31
end HigherReconstruction.PointRecovery.Morita.Table
end
