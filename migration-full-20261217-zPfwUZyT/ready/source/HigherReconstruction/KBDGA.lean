import HigherReconstruction.KBLeibniz

/-! Both maps of genuine unital dg algebras on the two underlying endomorphism complexes. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG.Interval
open HHPrimitive.COS HHBarMap.DGSide BarCoderivation Enriched
universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable (B : DG k C) {X Y : O} (f : B.chain.Cy X Y 0)

def span : AlgebraDG k :=
  letI := ring B X Y
  letI := algebra B X Y
  { T := Total B X Y
    W := piece B X Y
    d := delta B f
    valid := {
      grading := graded B X Y
      unit := one_mem B X Y
      product := fun h g => times_mem h g
      shift := fun h => step B f h
      square := square B f
      leibniz := fun h y => rule B f h y } }

def src : StrictDG (span B f).W (span B f).d (B.endDG X).W (B.endDG X).d where
  alg := AlgHom.ofLinearMap
    (show (span B f).T →ₗ[k] (B.endDG X).T from LinearMap.fst k (B.chain.raw.Hom X X)
      (B.chain.raw.Hom Y Y × B.chain.raw.Hom X Y)) rfl (fun _ _ => rfl)
  grade := fun h => left_weight h
  chain _ := rfl

def tgt : StrictDG (span B f).W (span B f).d (B.endDG Y).W (B.endDG Y).d where
  alg := AlgHom.ofLinearMap
    (show (span B f).T →ₗ[k] (B.endDG Y).T from
      (LinearMap.fst k (B.chain.raw.Hom Y Y) (B.chain.raw.Hom X Y)).comp
        (LinearMap.snd k (B.chain.raw.Hom X X) (B.chain.raw.Hom Y Y × B.chain.raw.Hom X Y))) rfl (fun _ _ => rfl)
  grade := fun h => right_weight h
  chain _ := rfl

theorem src_at (x : Total B X Y) : (src B f).alg x = x.1 := rfl
theorem tgt_at (x : Total B X Y) : (tgt B f).alg x = x.2.1 := rfl

#print axioms span
#print axioms src
#print axioms tgt

end HigherReconstruction.Periodic.Cat.DG.Interval
