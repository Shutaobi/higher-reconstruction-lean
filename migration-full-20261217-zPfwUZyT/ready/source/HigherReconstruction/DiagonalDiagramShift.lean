import HigherReconstruction.DiagonalDiagramSum
import HigherReconstruction.DiagonalConeMapping

/-! # Shift, telescope and augmentation as strict dg module maps -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}
open DiagonalCech
namespace Diagram
variable (D : Diagram M)

variable {X Y : Q.Obj}

theorem push_act (e : n+q=t) (g : (Q.arrows X Y).X q) (x : (D.seq Y).DS n) :
    (D.seq X).push t (D.sumAct n q t e g x) =
      D.sumAct n q t e g ((D.seq Y).push n x) := by
  induction x using (D.seq Y).ds_induction with
  | h0 => simp
  | hi i y =>
    rw [sumAct_ins,Seq.push_ins,Seq.push_ins,sumAct_ins,seq_step,seq_step,(D.up i).natural]
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

def difference : Natural D.coproduct D.coproduct where
  atObj X := {
    app := (D.seq X).diff
    comm := (D.seq X).sumD_diff }
  natural {X Y} n q t e g x := by
    change D.sumAct n q t e g x - (D.seq X).push t (D.sumAct n q t e g x) =
      D.sumAct n q t e g ((show (D.seq Y).DS n from x) - (D.seq Y).push n x)
    rw [map_sub,push_act]

theorem difference_ins (X : Q.Obj) (n : ℤ) (i : ℕ) (x : (D.seq X).part n i) :
    (D.difference.atObj X).app n ((D.seq X).ins n i x) =
      (D.seq X).ins n i x - (D.seq X).ins n (i+1) (((D.up i).atObj X).app n x) := by
  change (D.seq X).ins n i x - (D.seq X).push n ((D.seq X).ins n i x) = _
  rw [Seq.push_ins,D.seq_step]

abbrev telescope := coneOf D.difference

def sumLeg (X : Q.Obj) (n : ℤ) : (D.seq X).DS n →ₗ[Λ] (M.c X).X n :=
  ((D.proj X).descend n).comp ((D.seq X).send n)

theorem leg_ins (X : Q.Obj) (n : ℤ) (i : ℕ) (x : (D.seq X).part n i) :
    D.sumLeg X n ((D.seq X).ins n i x) = ((D.leg i).atObj X).app n x := by
  rw [sumLeg,LinearMap.comp_apply,Seq.send_ins,Projection.descend_put]
  rfl

theorem sumLeg_act (e : n+q=t) (g : (Q.arrows X Y).X q) (x : (D.seq Y).DS n) :
    D.sumLeg X t (D.sumAct n q t e g x) = M.act n q t e g (D.sumLeg Y n x) := by
  induction x using (D.seq Y).ds_induction with
  | h0 => simp
  | hi i y => rw [sumAct_ins,leg_ins,leg_ins,(D.leg i).natural]
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]

def epsilon : Natural D.telescope M where
  atObj X := (D.proj X).fromHocolim
  natural _ _ _ e g x := D.sumLeg_act e g x.1

def restrictSum : Natural D.coproduct M := D.epsilon.comp (Cells.fst D.difference)

theorem restrictSum_zero (X : Q.Obj) (n : ℤ) (x : (D.seq X).DS n) :
    (D.restrictSum.atObj X).app n ((D.difference.atObj X).app n x) = 0 := by
  change (D.proj X).descend n ((D.seq X).send n ((D.seq X).diff n x)) = 0
  rw [Seq.send_diff,map_zero]

#print axioms difference
#print axioms epsilon
#print axioms restrictSum_zero
end Diagram
end
end HigherReconstruction.DiagonalEnriched
