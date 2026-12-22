import HigherReconstruction.DiagonalWalkActualStandardPanelsAtMax31
import HigherReconstruction.DiagonalWalkActualDenseClosure31

/-! Density of the same native full map, read through literal across. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalDGA DiagonalTower FormalDiagonalHessian DiagonalRight
universe u v
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000

def LiteralKellerDense31 (k : Type u) [Field k] : Prop :=
  ∀ {A : Type (max u v)} [CommRing A] {p : Periodic A} (φ : k →+* A)
    (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (q : Total F), (F.obj ()).val=K →
      ∀ r : ℤ, Function.Bijective (actualWalkPullH31 (A:=F) q r)

theorem actualWalkStandardDenseAtMax31
    (Bs : ∀ C : Category.{u,max u v,0} k, ActualWalkBracket31 C.dg)
    (Bl : ∀ C : Category.{u,max u v,(max u v)+1} k, ActualWalkBracket31 C.dg)
    (Ks : LiteralKellerSameSize31.{u,v,0} k)
    (Kl : LiteralKellerSameSize31.{u,v,(max u v)+1} k)
    (Ka : LiteralKellerAcrossRight31.{u,v,(max u v)+1} k) (Kd : LiteralKellerDense31.{u,v} k)
    {A : Type (max u v)} [CommRing A] {p : Periodic A} (φ : k →+* A)
    (K : Probe A p) {U : DiagonalDGA.Algebra.{u,max u v} k}
    (F : (Table.single U).Embedding (framed φ (Cones.Thick φ K)).dg)
    (q : Total F) (h : (F.obj ()).val=K) :
    ((actualWalkPanelsAtMax31.{u,v,(max u v)+1} Bs Bl Ks Kl Ka).across
        (C:=solo U) (D:=framed φ (Cones.Thick φ K)) F q).run.Bij := by
  rw [actualWalkPanelsAtMax31_across31]
  exact actualWalkFullMap31_bij.{u,max u v,0,(max u v)+1,(max u v)+1,0}
    (actualWalkBracketAtMax31.{u,v,0} (Bs (solo U)))
    (actualWalkBracketAtMax31.{u,v,(max u v)+1} (Bl (framed φ (Cones.Thick φ K)))) q (Kd φ K F q h)

#print axioms LiteralKellerDense31
#print axioms actualWalkStandardDenseAtMax31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
