import HigherReconstruction.DiagonalDiagramSeq
import HigherReconstruction.DiagonalWireTransport

/-! # A witness gives a genuine wire on the direct sum, commuting with the shift -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Witness
variable {D : Diagram M} {X : Q.Obj} (w : Witness D X)

def sum (n t : ℤ) (e : n+w.b=t) : (D.seq X).DS t →ₗ[Λ] w.T.DS n :=
  DirectSum.lmap (fun i => (w.term i).app n t e)

theorem sum_ins (e : n+w.b=t) (i : ℕ) (x : (D.seq X).part t i) :
    w.sum n t e ((D.seq X).ins t i x) = w.T.ins n i ((w.term i).app n t e x) :=
  DirectSum.lmap_lof (fun j => (w.term j).app n t e) i x

theorem sum_bij (n t : ℤ) (e : n+w.b=t) : Function.Bijective (w.sum n t e) := by
  unfold sum
  exact ⟨(DirectSum.lmap_injective _).mpr (fun i => ((w.term i).iso n t e).1),
    (DirectSum.lmap_surjective _).mpr (fun i => ((w.term i).iso n t e).2)⟩

theorem sum_d (e : n+w.b=t) (x : (D.seq X).DS t) :
    w.T.sumD n (w.sum n t e x) = w.sum (n+1) (t+1) (shifted e) ((D.seq X).sumD t x) := by
  induction x using (D.seq X).ds_induction with
  | h0 => simp
  | hi i y =>
    rw [sum_ins,Seq.sumD_ins,Seq.sumD_ins,sum_ins,(w.term i).comm]
    rfl
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem sum_push (e : n+w.b=t) (x : (D.seq X).DS t) :
    w.T.push n (w.sum n t e x) = w.sum n t e ((D.seq X).push t x) := by
  induction x using (D.seq X).ds_induction with
  | h0 => simp
  | hi i y =>
    rw [sum_ins,Seq.push_ins,Seq.push_ins,sum_ins,w.move,D.seq_step]
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

theorem sum_diff (e : n+w.b=t) (x : (D.seq X).DS t) :
    w.T.diff n (w.sum n t e x) = w.sum n t e ((D.seq X).diff t x) := by
  simp only [Seq.diff,LinearMap.sub_apply,LinearMap.id_apply,map_sub,sum_push]

#print axioms sum_bij
#print axioms sum_diff
end Witness
end
end HigherReconstruction.DiagonalEnriched
