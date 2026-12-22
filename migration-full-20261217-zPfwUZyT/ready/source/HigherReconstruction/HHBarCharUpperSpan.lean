import HigherReconstruction.HHBarCharUpperAlgebra
import HigherReconstruction.HHBarCharUpperShiftIso

noncomputable section
namespace HigherReconstruction
open DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalRect DiagonalEnriched
universe u v
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 480000

namespace Characteristic.Upper

open StrictMaps
variable {f : Ar U V 0} {g : Ar V U 0} (hf : (H U V).d 0 f=0)
def left : Strict (triangular hf) (endDG U) where
  f := Bridge.fst (post U hf) (pre V hf)
  one := rfl
  mul _ _ _ := rfl

def right : Strict (triangular hf) (endDG V) where
  f := Bridge.snd (post U hf) (pre V hf)
  one := rfl
  mul _ _ _ := rfl

theorem cover_left (e : Inverse f g) : Cover (left e.df).f :=
  Bridge.cover_fst _ _ (pre_quasi V e)

theorem cover_right (e : Inverse f g) : Cover (right e.df).f :=
  Bridge.cover_snd _ _ (post_quasi U e)

theorem quasi_pair (e : Inverse f g) : Quasi (left e.df).f ∧ Quasi (right e.df).f :=
  ⟨(cover_left e).quasi, (cover_right e).quasi⟩

variable {k : Type v} [Field k] (φ : k →+* A)
abbrev Endk (U : Probe A p) := over φ (endDG U)

/-- The middle algebra and the *two strict dg maps*, not merely
existence of an isomorphism of the graded cohomology rings. -/
structure Span (B C : DiagonalDGA.Algebra.{v,u} k) where
  ring : DiagonalDGA.Algebra.{v,u} k
  l : DiagonalDGA.Morphism (RingHom.id k) ring B
  r : DiagonalDGA.Morphism (RingHom.id k) ring C
  lq : Cover l.f
  rq : Cover r.f

def build (r : ℤ) {f : Ar U (V.shift r) 0} {g : Ar (V.shift r) U 0}
    (e : Inverse f g) : Span (Endk φ U) (Endk φ V) where
  ring := over φ (triangular e.df)
  l := ground φ (left e.df)
  r := ground φ ((desuspend V r).comp (right e.df))
  lq := ground_cover φ (cover_left e)
  rq := ground_cover φ (Strict.comp_cover (back_cover V r) (cover_right e) (back_injective V r))

variable (e : i+j=0) (x : (hom U.obj V.obj).X i) (y : (hom V.obj U.obj).X j)
  (hx : (hom U.obj V.obj).d i x = 0) (hy : (hom V.obj U.obj).d j y = 0)
  (yx : pull U.obj V.obj U.obj j i 0 (by omega) x y - idP U ∈
    boundaries (hom U.obj U.obj) 0)
  (xy : pull V.obj U.obj V.obj i j 0 e y x - idP V ∈
    boundaries (hom V.obj V.obj) 0)

def coneSpan : Span (Endk φ U) (Endk φ V) :=
  build φ i (shifted e x y hx hy yx xy)

include e x y hx hy yx xy in
theorem primitive_end :
    ∃ (B : DiagonalDGA.Algebra.{v,u} k)
      (l : DiagonalDGA.Morphism (RingHom.id k) B (Endk φ U))
      (r : DiagonalDGA.Morphism (RingHom.id k) B (Endk φ V)),
      Quasi l.f ∧ Quasi r.f := by
  let S := coneSpan φ e x y hx hy yx xy
  exact ⟨S.ring,S.l,S.r,S.lq.quasi,S.rq.quasi⟩

#print axioms quasi_pair
#print axioms coneSpan
#print axioms primitive_end
#check primitive_end


end Characteristic.Upper
end HigherReconstruction
