import HigherReconstruction.HHBarCharDGCornerIso

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

namespace Idem
/-- Actual opposite homogeneous matrix units; the integer pair is
stored symmetrically so that reversal of a link is strict. -/
structure Link (P Q : Idem B) where
  a : ℤ
  b : ℤ
  e : a+b=0
  l : B.c.X a
  r : B.c.X b
  dl : B.c.d a l=0
  dr : B.c.d b r=0
  lr : B.m e l r = P.e
  rl : B.m ((add_comm b a).trans e) r l = Q.e
  pl : B.m (zero_add a) P.e l = l
  lq : B.m (add_zero a) l Q.e = l
  qr : B.m (zero_add b) Q.e r = r
  rp : B.m (add_zero b) r P.e = r

namespace Link
variable {P Q : Idem B} (E : Link P Q)

def symm : Link Q P :=
  ⟨E.b,E.a,(add_comm _ _).trans E.e,E.r,E.l,E.dr,E.dl,E.rl,E.lr,E.qr,E.rp,E.pl,E.lq⟩

theorem degree (i : ℤ) : E.a+i+E.b=i := by have := E.e;omega

def wrap (i : ℤ) : B.c.X i →ₗ[k] B.c.X i :=
  ((B.m (E.degree i)).flip E.r).comp (B.m rfl E.l)

theorem wrap_mem (x : B.c.X i) : E.wrap i x ∈ P.part i := by
  let t := E.degree i
  change B.m (zero_add i) P.e (B.m t (B.m rfl E.l x) E.r) = B.m t (B.m rfl E.l x) E.r ∧
    B.m (add_zero i) (B.m t (B.m rfl E.l x) E.r) P.e = B.m t (B.m rfl E.l x) E.r
  constructor
  · rw [← assoc (zero_add (E.a+i)) t t (zero_add i),
      ← assoc (zero_add E.a) rfl rfl (zero_add (E.a+i)),E.pl]
  · rw [assoc t (add_zero i) (add_zero E.b) t,E.rp]

def bare (i : ℤ) : Q.c.X i →ₗ[k] P.c.X i :=
  ((E.wrap i).comp (Q.part i).subtype).codRestrict _ (fun x => E.wrap_mem x.val)

theorem raw (x : Q.c.X i) : (E.bare i x).val =
    B.m (E.degree i) (B.m rfl E.l x.val) E.r := rfl

theorem back (x : Q.c.X i) :
    B.m rfl (E.bare i x).val E.l = B.m (add_comm _ _) E.l x.val := by
  have d := E.e
  rw [E.raw,assoc (E.degree i) rfl (show E.b+E.a=0 by omega) (by omega),E.rl,
    assoc rfl _ (add_zero i) (add_comm _ _),
    show B.m (add_zero i) x.val Q.e = x.val from x.property.2]

theorem cancel (x y : P.c.X i) (e : B.m rfl x.val E.l = B.m rfl y.val E.l) : x=y := by
  have d := E.e
  have h := congrArg (fun w => B.m (show i+E.a+E.b=i by omega) w E.r) e
  dsimp only at h
  rw [assoc rfl (show i+E.a+E.b=i by omega) E.e (add_zero i),assoc rfl (show i+E.a+E.b=i by omega) E.e (add_zero i),E.lr,
      show B.m (add_zero i) x.val P.e = x.val from x.property.2,
      show B.m (add_zero i) y.val P.e = y.val from y.property.2] at h
  exact Subtype.ext h

#print axioms bare
#print axioms cancel
end Link
end Idem


end HigherReconstruction.Characteristic.Corner
