import HigherReconstruction.DiagonalBRTVCWOmegaCupNativeCast31
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupCut31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularInternal

/-! The two actual bounded three-cut readings before reassociating
anything. Both are computed with the literal same middle complex
terms; the output paths are recorded explicitly. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem cupTripleLeftOut31 (r s q : ℤ) (p m l t uₒ v : ℕ) (i : ℤ) :
    idx q l v (idx s m uₒ (idx r p t i)) = idx ((r+s)+q) ((p+m)+l) ((t+uₒ)+v) i :=
  (congrArg (idx q l v) (cupIdx31 r s p m t uₒ i)).trans
    (cupIdx31 (r+s) q (p+m) l (t+uₒ) v i)

theorem cupTripleRightOut31 (r s q : ℤ) (p m l t uₒ v : ℕ) (i : ℤ) :
    idx q l v (idx s m uₒ (idx r p t i)) = idx (r+(s+q)) (p+(m+l)) (t+(uₒ+v)) i :=
  (cupIdx31 s q m l uₒ v (idx r p t i)).trans
    (cupIdx31 r (s+q) p (m+l) t (uₒ+v) i)

def boundedCupTripleLeft31 (r s q : ℤ) (p m l t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    RowAt k (A.term i) (D.term (idx ((r+s)+q) ((p+m)+l) ((t+uₒ)+v) i)) ((p+m)+l) ((t+uₒ)+v) :=
  (cupOutCast31 k D (r+s) q (p+m) l (t+uₒ) v i).comp
    (cupRow31 k (r+s) q (boundedCupCut31 k r s t uₒ p m a b i) (c l (idx (r+s) (p+m) (t+uₒ) i)))

def boundedCupTripleRight31 (r s q : ℤ) (p m l t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    RowAt k (A.term i) (D.term (idx (r+(s+q)) (p+(m+l)) (t+(uₒ+v)) i)) (p+(m+l)) (t+(uₒ+v)) :=
  (cupOutCast31 k D r (s+q) p (m+l) t (uₒ+v) i).comp
    (cupRow31 k r (s+q) (a p i) (boundedCupCut31 k s q uₒ v m l b c (idx r p t i)))

theorem boundedCupTripleLeft_read31 (r s q : ℤ) (p m l t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ)
    (x : stage k (A.term i) ((p+m)+l)) :
    boundedCupTripleLeft31 k r s q p m l t uₒ v a b c i x =
      move k D ((t+uₒ)+v) (cupTripleLeftOut31 r s q p m l t uₒ v i)
        (cupRow31 k (r+s) q (cupRow31 k r s (a p i) (b m (idx r p t i)))
          (c l (idx s m uₒ (idx r p t i))) x) := by
  let e := cupIdx31 r s p m t uₒ i
  let E := cupIdx31 (r+s) q (p+m) l (t+uₒ) v i
  let f := cupRow31 k r s (a p i) (b m (idx r p t i))
  have h : cupRow31 k (r+s) q ((move k C (t+uₒ) e).comp f) (c l (idx (r+s) (p+m) (t+uₒ) i)) x =
      move k D ((t+uₒ)+v) (congrArg (idx q l v) e)
        (cupRow31 k (r+s) q f (c l (idx s m uₒ (idx r p t i))) x) :=
    LinearMap.congr_fun (cupRow_middleRel31 k C D (idx q l v) e (r+s) q f (c l)) x
  change move k D ((t+uₒ)+v) E
    (cupRow31 k (r+s) q ((move k C (t+uₒ) e).comp f) (c l (idx (r+s) (p+m) (t+uₒ) i)) x) = _
  rw [h]
  exact move_comp k D ((t+uₒ)+v) (congrArg (idx q l v) e) E _

theorem boundedCupTripleRight_read31 (r s q : ℤ) (p m l t uₒ v : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ)
    (x : stage k (A.term i) (p+(m+l))) :
    boundedCupTripleRight31 k r s q p m l t uₒ v a b c i x =
      move k D (t+(uₒ+v)) (cupTripleRightOut31 r s q p m l t uₒ v i)
        (cupRow31 k r (s+q) (a p i) (cupRow31 k s q (b m (idx r p t i))
          (c l (idx s m uₒ (idx r p t i)))) x) := by
  let e := cupIdx31 s q m l uₒ v (idx r p t i)
  let E := cupIdx31 r (s+q) p (m+l) t (uₒ+v) i
  let g := cupRow31 k s q (b m (idx r p t i)) (c l (idx s m uₒ (idx r p t i)))
  have h : cupRow31 k r (s+q) (a p i) ((move k D (uₒ+v) e).comp g) x =
      move k D (t+(uₒ+v)) e (cupRow31 k r (s+q) (a p i) g x) :=
    LinearMap.congr_fun (cupRow_targetRel31 k D e r (s+q) (a p i) g) x
  change move k D (t+(uₒ+v)) E (cupRow31 k r (s+q) (a p i) ((move k D (uₒ+v) e).comp g) x) = _
  rw [h]
  exact move_comp k D (t+(uₒ+v)) e E _

#print axioms boundedCupTripleLeft_read31
#print axioms boundedCupTripleRight_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
