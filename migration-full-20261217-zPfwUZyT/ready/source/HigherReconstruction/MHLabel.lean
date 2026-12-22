import HigherReconstruction.MHAnchor

/-!
# The actual induced unital algebra labels, not an arbitrary vector-space identification
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
universe u
variable {k : Type u} [Field k] {S T U : DG k}

open Joint HAdjoin
variable {R B : Type u} [Ring R] [Ring B] [Algebra k R] [Algebra k B]
  (X : HAdjoin.Data k R) (Y : HAdjoin.Data k B)

set_option maxHeartbeats 1100000

theorem labels_mul (a b : Coh.H (Source.dg X)) :
    labels X ((Coh.algebra (Source.dg X)).mul a b) = labels X a * labels X b := by
  obtain ⟨a,rfl⟩ := (Coh.B (Source.dg X)).mkQ_surjective a
  obtain ⟨b,rfl⟩ := (Coh.B (Source.dg X)).mkQ_surjective b
  change labels X (Coh.classOf (Source.dg X) ((Coh.cycles (Source.dg X)).mul a b)) =
    labels X (Coh.classOf (Source.dg X) a) * labels X (Coh.classOf (Source.dg X) b)
  rw [labels_mk,labels_mk,labels_mk]
  exact map_mul (aug X) (a.val : X.Q) (b.val : X.Q)

def label : (Coh.algebra (Source.dg X)).carrier.T ≃ₐ[k] X.words.fragment.H0 where
  toEquiv := (labels X).toEquiv
  map_add' := map_add (labels X)
  map_mul' := labels_mul X
  commutes' := by
    intro r
    change labels X (r • (Coh.algebra (Source.dg X)).one) = _
    rw [map_smul]
    have h : labels X (Coh.algebra (Source.dg X)).one = 1 :=
      (labels_mk X (Coh.cycles (Source.dg X)).one).trans (map_one (aug X))
    rw [h,Algebra.algebraMap_eq_smul_one]

theorem label_apply (a : Coh.H (Source.dg X)) :
    label X a = fullH0 X ((anchor X).equiv 0 (coho (Source.dg X) 0 a)) := rfl

theorem label_mk (z : Coh.Z (Source.dg X)) :
    label X (Coh.classOf (Source.dg X) z) = aug X z.val := labels_mk X z

#print axioms label
#print axioms label_mk
end HigherReconstruction.PCDual.Handoff
