import HigherReconstruction.DiagonalWireSum

/-! # The actual telescope augmentation is objectwise a quasi-isomorphism -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Witness
variable {D : Diagram M} {X : Q.Obj} (w : Witness D X)


def transfer : Wire (D.seq X).hocolim w.T.hocolim w.b where
  app n t e := (w.sum n t e).prodMap (w.sum (n+1) (t+1) (shifted e))
  iso n t e := (w.sum_bij n t e).prodMap (w.sum_bij (n+1) (t+1) (shifted e))
  comm n t e x := by
    apply Prod.ext
    · change w.T.sumD n (w.sum n t e x.1) + w.T.diff (n+1)
        (w.sum (n+1) (t+1) (shifted e) x.2) =
        w.sum (n+1) (t+1) (shifted e) ((D.seq X).sumD t x.1 + (D.seq X).diff (t+1) x.2)
      rw [map_add,sum_d,sum_diff]
    · change -w.T.sumD (n+1) (w.sum (n+1) (t+1) (shifted e) x.2) =
        w.sum (n+1+1) (t+1+1) (shifted (shifted e)) (-(D.seq X).sumD (t+1) x.2)
      rw [map_neg,sum_d]

theorem sum_descend (e : n+w.b=t) (x : (D.seq X).DS t) :
    w.proj.descend n (w.T.send n (w.sum n t e x)) =
      w.base.app n t e ((D.proj X).descend t ((D.seq X).send t x)) := by
  induction x using (D.seq X).ds_induction with
  | h0 => simp
  | hi i y =>
    rw [sum_ins,Seq.send_ins,Seq.send_ins,Projection.descend_put,Projection.descend_put]
    exact w.leg i n t e y
  | hadd a b ha hb => simp only [map_add,ha,hb]

theorem telescope_quasi (w : Witness D X) :
    Quasi (D.proj X).fromHocolim :=
  Wire.transfer w.transfer w.base (D.proj X).fromHocolim w.proj.fromHocolim
    w.telescope (fun _ _ e x => w.sum_descend e x.1)

#print axioms transfer
#print axioms telescope_quasi
end Witness
end
end HigherReconstruction.DiagonalEnriched
