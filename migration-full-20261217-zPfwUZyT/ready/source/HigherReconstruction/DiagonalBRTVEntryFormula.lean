import HigherReconstruction.DiagonalBRTVLiteral
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

variable {f : A} {X Y Z : Probe A (AddMonoidAlgebra.single 1 f)}

variable (φ : k →+* A) {q r' t : Label f}

def raw {q r : Label f} (x : ((literal φ f).dg.hom q r).X n) :
    Matrix r.down.size.idx q.down.size.idx A := x.val

theorem read_at (x : Ar (castProbe q) (castProbe r') n) :
    raw φ (q:=q) (r:=r') (n:=n) ((chart φ f).e q r' n x) = matrix x := rfl

theorem entry_d (x : ((literal φ f).dg.hom q r').X n) :
    raw φ (((literal φ f).dg.hom q r').d n x) =
      r'.down.D * raw φ x - twist n (raw φ x * q.down.D) := by
  obtain ⟨a,rfl⟩ := ((chart φ f).e q r' n).surjective x
  rw [show ((literal φ f).dg.hom q r').d n ((chart φ f).e q r' n a) =
      (chart φ f).e q r' (n+1) ((H (castProbe q) (castProbe r')).d n a) from
        (chart φ f).on_d a]
  exact (differential (U:=q.down.realize) (V:=r'.down.realize) (n:=n) a).trans
    (by rw [Factor.read_odd,Factor.read_odd]; rfl)

theorem entry_mul (e : n+m=i) (x : ((literal φ f).dg.hom r' t).X n)
    (y : ((literal φ f).dg.hom q r').X m) :
    raw φ ((literal φ f).dg.m e x y) = raw φ x * raw φ y := by
  obtain ⟨a,rfl⟩ := ((chart φ f).e r' t n).surjective x
  obtain ⟨b,rfl⟩ := ((chart φ f).e q r' m).surjective y
  exact (congrArg (raw φ (n:=i) (q:=q) (r:=t)) ((chart φ f).on_mul e a b)).trans
    (mul (U:=castProbe q) (V:=castProbe r') (W:=castProbe t) e a b)

theorem entry_id (q : Label f) [DecidableEq q.down.size.idx] :
    raw φ ((literal φ f).dg.id q) = 1 :=
  identity (castProbe q)

#print axioms entry_d
#print axioms entry_mul
#print axioms entry_id
end Z2
end HigherReconstruction.PointRecovery.Morita
end
