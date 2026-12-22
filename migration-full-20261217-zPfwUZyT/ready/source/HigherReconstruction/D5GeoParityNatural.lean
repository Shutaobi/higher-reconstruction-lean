import HigherReconstruction.D5GeoParityExact

/-!
Naturality and the one-sided lifting criterion. Only multiplication
on the left is needed, and only two of the cochain-level squares are
used. No identification of the connecting morphism with an externally
supplied bimodule map is required.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Parity
universe u
variable {K : Type u} [Field K]
variable {C C' C'' : Complex K}
    {H H' J J' : Type u} [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H']
    [AddCommGroup J] [Module K J] [AddCommGroup J'] [Module K J']

namespace Reduction
variable (s : Reduction C C') (A' : Classes C' H') (B : Classes C.flip J)

theorem natural {a : H' →ₗ[K] H'} {b : J →ₗ[K] J}
    (p : Morph C C) (q : Morph C' C')
    (pr : ∀ x, s.r.f (p.f x) = q.f (s.r.f x))
    (pt : ∀ y, s.t.g (p.g y) = p.g (s.t.g y))
    (pa : Induces q A' A' a) (pb : Induces p.flip B B b) (x : H') :
    s.connecting A' B (a x) = b (s.connecting A' B x) := by
  obtain ⟨w,z,v,hw,hv,hz,hb⟩ := s.connects A' B x
  rw [← s.connects_iff]
  refine ⟨p.f w, q.cycles z, p.flip.cycles v, ?_, ?_, ?_, ?_⟩
  · rw [pr,hw,Morph.cycles_apply]
  · rw [p.d,hv,← pt]
    rfl
  · rw [pa,hz]
  · rw [pb,hb]

theorem lift {A : Classes C H} {r : H →ₗ[K] H'} {u : J →ₗ[K] J}
    (hr : Induces s.r A A' r) (hu : Induces s.t.flip B B u)
    {a : H' →ₗ[K] H'} {b : J →ₗ[K] J}
    (p : Morph C C) (q : Morph C' C')
    (pr : ∀ x, s.r.f (p.f x) = q.f (s.r.f x))
    (pt : ∀ y, s.t.g (p.g y) = p.g (s.t.g y))
    (pa : Induces q A' A' a) (pb : Induces p.flip B B b)
    (reg : ∀ y, b y=y → u y=0 → y=0) (x : H') (fixed : a x=x) :
    ∃ y, r y=x := by
  apply (s.exact_middle A' B hr x).mp
  apply reg
  · rw [← s.natural A' B p q pr pt pa pb,fixed]
  · exact (s.exact_right A' B hu _).mpr ⟨x,rfl⟩

end Reduction

end Parity
end HigherReconstruction.D5Contact.Formal.Geometry
