import HigherReconstruction.HHBarCharDGCornerConjugate

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

open DiagonalRight
namespace Idem.Link
variable {P Q : Idem B} (E : Link P Q)

variable (f : Morphism (RingHom.id k) B C)

def image : Link (P.image f) (Q.image f) where
  a := E.a
  b := E.b
  e := E.e
  l := f.f.app E.a E.l
  r := f.f.app E.b E.r
  dl := by
    change (forget (RingHom.id k) C.c).d E.a (f.f.app E.a E.l)=0
    rw [f.f.comm,E.dl,map_zero]
  dr := by
    change (forget (RingHom.id k) C.c).d E.b (f.f.app E.b E.r)=0
    rw [f.f.comm,E.dr,map_zero]
  lr := (f.mul E.e _ _).symm.trans (congrArg (f.f.app 0) E.lr)
  rl := (f.mul _ _ _).symm.trans (congrArg (f.f.app 0) E.rl)
  pl := (f.mul _ _ _).symm.trans (congrArg (f.f.app _) E.pl)
  lq := (f.mul _ _ _).symm.trans (congrArg (f.f.app _) E.lq)
  qr := (f.mul _ _ _).symm.trans (congrArg (f.f.app _) E.qr)
  rp := (f.mul _ _ _).symm.trans (congrArg (f.f.app _) E.rp)

theorem bare_natural (x : Q.c.X i) :
    (P.induced f).f.app i (E.bare i x) =
      (E.image f).bare i ((Q.induced f).f.app i x) := by
  apply Subtype.ext
  change f.f.app i (E.bare i x).val = _
  rw [E.raw,f.mul,f.mul]
  rfl

theorem natural (x : Q.c.X i) :
    (P.induced f).f.app i (E.conjugation.eq i x) =
      (E.image f).conjugation.eq i ((Q.induced f).f.app i x) := by
  change (P.induced f).f.app i (E.bij i x) =
      (E.image f).bij i ((Q.induced f).f.app i x)
  rw [E.bij_apply,twist_map,E.bare_natural]
  exact ((E.image f).bij_apply _).symm

#print axioms natural
end Idem.Link


end HigherReconstruction.Characteristic.Corner
