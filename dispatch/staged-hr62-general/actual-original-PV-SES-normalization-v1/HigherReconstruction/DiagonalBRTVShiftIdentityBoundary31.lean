import HigherReconstruction.DiagonalBRTVTableConeInvertibleFromEpsilon31
import HigherReconstruction.DiagonalBRTVAdmitShift

/-! A represented shift of the actual contracted kernel inherits a
genuine dg contraction. Only its given graded shift arrows are used. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (exacts)
open DiagonalEnriched (boundaries boundary_at)
universe u v w
variable {k : Type u} [Field k] {O : Type w}
variable {L : Table.{u,v,w} k O} {X Y : O}
set_option maxRecDepth 4700

theorem identityBoundary_of_ident_zero31 (hz : L.ident Y = 0) :
    ∃ ε : (L.hom Y Y).X (-1), (L.hom Y Y).d (-1) ε = L.id Y := by
  let H := L.hom Y Y
  let z : L.ZMap Y Y 0 := ⟨L.id Y,L.closed Y⟩
  have h : z ∈ exacts H 0 := (Submodule.Quotient.mk_eq_zero (exacts H 0)).mp hz
  let y : H.X ((-1:ℤ)+1) := L.id Y
  have hy : y ∈ boundaries H ((-1:ℤ)+1) := h
  exact (boundary_at (D:=H) (n:=(-1:ℤ)) y).mp hy

theorem shiftIdentityBoundary_of_identityBoundary31 {n : ℤ} (hs : L.Shift Y X n)
    (ε : (L.hom X X).X (-1)) (he : (L.hom X X).d (-1) ε = L.id X) :
    ∃ ε' : (L.hom Y Y).X (-1), (L.hom Y Y).d (-1) ε' = L.id Y := by
  obtain ⟨a,b,ha,_⟩ := hs
  obtain ⟨x,rfl⟩ := (exacts (L.hom Y X) n).mkQ_surjective a
  obtain ⟨y,rfl⟩ := (exacts (L.hom X Y) (-n)).mkQ_surjective b
  have hx : x.val ∈ boundaries (L.hom Y X) n := by
    obtain ⟨i,rfl⟩ : ∃ i : ℤ, n = i+1 := ⟨n-1,by omega⟩
    exact (boundary_at (D:=L.hom Y X) (n:=i) x.val).mpr
      ((homAcyclic_of_identityBoundary31 (L:=L) Y ε he) i x.val x.property)
  have hz : L.zcomp (neg_add_cancel n) y x ∈ exacts (L.hom Y Y) 0 :=
    L.right (neg_add_cancel n) y hx
  exact identityBoundary_of_ident_zero31
    (ha.symm.trans ((L.comp_cls (neg_add_cancel n) y x).trans
      ((Submodule.Quotient.mk_eq_zero (exacts (L.hom Y Y) 0)).mpr hz)))

#print axioms identityBoundary_of_ident_zero31
#print axioms shiftIdentityBoundary_of_identityBoundary31
end HigherReconstruction.PointRecovery.Morita.Table
end
