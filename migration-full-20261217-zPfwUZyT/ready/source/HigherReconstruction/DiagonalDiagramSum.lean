import HigherReconstruction.DiagonalDiagramSeq

/-! # The coproduct as an actual right dg module -/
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

def sumAct (n q t : ℤ) (e : n+q=t) :
    (Q.arrows X Y).X q →ₗ[Λ] (D.seq Y).DS n →ₗ[Λ] (D.seq X).DS t where
  toFun g := DirectSum.lmap (fun i => (D.stage i).act n q t e g)
  map_add' g h := by
    apply LinearMap.ext
    intro x
    apply DirectSum.ext
    intro i
    exact LinearMap.congr_fun (map_add ((D.stage i).act n q t e) g h) (x i)
  map_smul' a g := by
    apply LinearMap.ext
    intro x
    apply DirectSum.ext
    intro i
    exact LinearMap.congr_fun (map_smul ((D.stage i).act n q t e) a g) (x i)

theorem sumAct_ins (e : n+q=t) (g : (Q.arrows X Y).X q) (i : ℕ) (x : (D.seq Y).part n i) :
    D.sumAct n q t e g ((D.seq Y).ins n i x) =
      (D.seq X).ins t i ((D.stage i).act n q t e g x) :=
  DirectSum.lmap_lof (fun j => (D.stage j).act n q t e g) i x

theorem sum_leibniz (n q : ℤ) (x : (D.seq Y).DS n) (g : (Q.arrows X Y).X q) :
    (D.seq X).sumD (n+q) (D.sumAct n q _ rfl g x) =
      D.sumAct (n+1) q (n+q+1) (by omega) g ((D.seq Y).sumD n x) +
      twist n (D.sumAct n (q+1) (n+q+1) (by omega) ((Q.arrows X Y).d q g) x) := by
  induction x using (D.seq Y).ds_induction with
  | h0 =>
    simp only [map_zero]
    simp [twist]
  | hi i y =>
    rw [sumAct_ins,Seq.sumD_ins,Seq.sumD_ins,sumAct_ins,sumAct_ins]
    exact (congrArg ((D.seq X).ins (n+q+1) i) ((D.stage i).leibniz n q y g)).trans
      ((map_add _ _ _).trans (congrArg (_ + ·) (twist_map _ _ _)))
  | hadd a b ha hb =>
    simp only [map_add,ha,hb]
    unfold twist
    split <;> abel

def coproduct : ModuleR Q where
  c X := {
    X := (D.seq X).DS
    d := (D.seq X).sumD
    dd := (D.seq X).sumD_sq }
  act := D.sumAct
  unital X n x := by
    apply DirectSum.ext
    intro i
    exact (D.stage i).unital X n (x i)
  assoc n q r x g f := by
    apply DirectSum.ext
    intro i
    exact (D.stage i).assoc n q r (x i) g f
  leibniz := D.sum_leibniz

def inject (i : ℕ) : Natural (D.stage i) D.coproduct where
  atObj X := {
    app n := (D.seq X).ins n i
    comm n x := (D.seq X).sumD_ins n i x }
  natural _ _ _ e g x := (D.sumAct_ins e g i x).symm

#print axioms coproduct
#print axioms inject
end Diagram
end
end HigherReconstruction.DiagonalEnriched
