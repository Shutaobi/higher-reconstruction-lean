import HigherReconstruction.D5GeoFold

/-!
The parity complex of maps between matrix factorizations is strict
two-periodic. Its designated first term can be either parity. K-linear
differentials suffice for the boundary calculation, so the reduction
may have different ambient scalars. No cohomology exactness is assumed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Parity
universe u
variable {K : Type u} [Field K]

structure Complex (K : Type u) [Field K] where
  U : Type u
  V : Type u
  [uadd : AddCommGroup U]
  [vadd : AddCommGroup V]
  [umod : Module K U]
  [vmod : Module K V]
  d : U →ₗ[K] V
  e : V →ₗ[K] U
  ed : ∀ x, e (d x) = 0
  de : ∀ y, d (e y) = 0

attribute [instance] Complex.uadd Complex.vadd Complex.umod Complex.vmod
variable {C C' C'' : Complex K}
    {H H' J J' : Type u} [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
    [AddCommGroup J] [Module K J] [AddCommGroup J'] [Module K J']

def Complex.flip (C : Complex K) : Complex K where
  U := C.V
  V := C.U
  d := C.e
  e := C.d
  ed := C.de
  de := C.ed

abbrev Complex.Z (C : Complex K) := LinearMap.ker C.d

structure Morph (C C' : Complex K) where
  f : C.U →ₗ[K] C'.U
  g : C.V →ₗ[K] C'.V
  d : ∀ x, C'.d (f x) = g (C.d x)
  e : ∀ y, C'.e (g y) = f (C.e y)

namespace Morph

def flip (p : Morph C C') : Morph C.flip C'.flip where
  f := p.g
  g := p.f
  d := p.e
  e := p.d

def cycles (p : Morph C C') : C.Z →ₗ[K] C'.Z :=
  (p.f.comp C.Z.subtype).codRestrict C'.Z (by
    intro x
    have h := LinearMap.mem_ker.mp x.property
    change C'.d (p.f x.val) = 0
    rw [p.d,h,map_zero])

theorem cycles_apply (p : Morph C C') (x : C.Z) : (p.cycles x).val = p.f x.val := rfl

end Morph

structure Classes (C : Complex K) (H : Type u) [AddCommGroup H] [Module K H] where
  q : C.Z →ₗ[K] H
  onto : Function.Surjective q
  zero : ∀ z : C.Z, q z = 0 ↔ ∃ y : C.V, C.e y = z.val

def Induces (p : Morph C C') (A : Classes C H) (A' : Classes C' H')
    (f : H →ₗ[K] H') : Prop := ∀ z : C.Z, A'.q (p.cycles z) = f (A.q z)

theorem Classes.eq (A : Classes C H) (x y : C.Z) :
    A.q x = A.q y ↔ ∃ a : C.V, C.e a = x.val - y.val := by
  rw [← sub_eq_zero,← map_sub,A.zero]
  rfl

structure Reduction (C C' : Complex K) where
  t : Morph C C
  r : Morph C C'
  inj : Function.Injective t.f
  inj' : Function.Injective t.g
  onto : Function.Surjective r.f
  onto' : Function.Surjective r.g
  ker : ∀ x, r.f x = 0 ↔ ∃ y, t.f y=x
  ker' : ∀ y, r.g y = 0 ↔ ∃ x, t.g x=y

namespace Reduction

def flip (s : Reduction C C') : Reduction C.flip C'.flip where
  t := s.t.flip
  r := s.r.flip
  inj := s.inj'
  inj' := s.inj
  onto := s.onto'
  onto' := s.onto
  ker := s.ker'
  ker' := s.ker

theorem kill (s : Reduction C C') (x) : s.r.f (s.t.f x) = 0 := (s.ker _).mpr ⟨x,rfl⟩
theorem kill' (s : Reduction C C') (x) : s.r.g (s.t.g x) = 0 := (s.ker' _).mpr ⟨x,rfl⟩

theorem exact_reduction (s : Reduction C C') {A : Classes C H} {A' : Classes C' H'}
    {t : H →ₗ[K] H} {r : H →ₗ[K] H'} (ht : Induces s.t A A t) (hr : Induces s.r A A' r) (a : H) :
    r a=0 ↔ ∃ b, t b=a := by
  constructor
  · obtain ⟨x,rfl⟩ := A.onto a
    intro h
    rw [← hr,A'.zero] at h
    obtain ⟨w,hw⟩ := h
    obtain ⟨v,rfl⟩ := s.onto' w
    rw [s.r.e,Morph.cycles_apply] at hw
    obtain ⟨y,hy⟩ := (s.ker (x.val-C.e v)).mp (by rw [map_sub,hw,sub_self])
    have zy : C.d y=0 := by
      apply s.inj'
      rw [← s.t.d,hy,map_sub,LinearMap.mem_ker.mp x.property,C.de,sub_zero,map_zero]
    let z : C.Z := ⟨y,zy⟩
    refine ⟨A.q z,?_⟩
    rw [← ht,eq_comm,A.eq]
    exact ⟨v,by rw [Morph.cycles_apply]; change C.e v=x.val-s.t.f y; rw [hy,sub_sub_cancel]⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨x,rfl⟩ := A.onto b
    have h : s.r.cycles (s.t.cycles x)=0 := Subtype.ext (s.kill x.val)
    rw [← ht,← hr,h,map_zero]

end Reduction

end Parity
end HigherReconstruction.D5Contact.Formal.Geometry
