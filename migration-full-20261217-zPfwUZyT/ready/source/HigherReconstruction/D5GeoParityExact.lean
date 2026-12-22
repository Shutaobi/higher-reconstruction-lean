import HigherReconstruction.D5GeoParityGraph

/-!
Exactness at both ends of the connecting morphism. In the
application H is odd, J even. No surjectivity on all odd classes
is claimed (or required).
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

theorem exact_middle {A : Classes C H} {r : H →ₗ[K] H'}
    (hr : Induces s.r A A' r) (a : H') : s.connecting A' B a = 0 ↔ ∃ b, r b=a := by
  rw [← s.connects_iff]
  constructor
  · rintro ⟨w,z,v,hw,hv,rfl,hb⟩
    obtain ⟨x,hx⟩ := (B.zero v).mp hb
    change C.d x = v.val at hx
    have g : C.d (w-s.t.f x) = 0 := by rw [map_sub,hv,s.t.d,hx,sub_self]
    let y : C.Z := ⟨w-s.t.f x,g⟩
    have eq : s.r.cycles y=z := by
      apply Subtype.ext
      change s.r.f (w-s.t.f x) = z.val
      rw [map_sub,hw,s.kill,sub_zero]
    exact ⟨A.q y,by rw [← hr,eq]⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨z,rfl⟩ := A.onto b
    exact ⟨z.val,s.r.cycles z,0,rfl,
      by rw [LinearMap.mem_ker.mp z.property]; exact (map_zero _).symm,hr z,map_zero _⟩

theorem exact_right {u : J →ₗ[K] J} (hu : Induces s.t.flip B B u) (b : J) :
    u b=0 ↔ ∃ a, s.connecting A' B a=b := by
  constructor
  · obtain ⟨v,rfl⟩ := B.onto b
    intro h
    rw [← hu,B.zero] at h
    obtain ⟨x,hx⟩ := h
    change C.d x=s.t.g v.val at hx
    have z : C'.d (s.r.f x) = 0 := by rw [s.r.d,hx,s.kill']
    exact ⟨A'.q ⟨s.r.f x,z⟩,(s.connects_iff A' B _ _).mp ⟨x,_,v,rfl,hx,rfl,rfl⟩⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨w,z,v,_,hv,_,e⟩ := s.connects A' B a
    rw [← e,← hu,B.zero]
    exact ⟨w,hv⟩

variable {s A' B} {A : Classes C H} {t : H →ₗ[K] H} {r : H →ₗ[K] H'}
    {u : J →ₗ[K] J}

theorem short_exact (ht : Induces s.t A A t) (hr : Induces s.r A A' r)
    (hu : Induces s.t.flip B B u) :
    ∃ (i : (H ⧸ LinearMap.range t) →ₗ[K] H') (p : H' →ₗ[K] LinearMap.ker u),
      (∀ a, i ((LinearMap.range t).mkQ a)=r a) ∧
      (∀ b, (p b).val=s.connecting A' B b) ∧ Function.Injective i ∧
      (∀ x, p x=0 ↔ ∃ y, i y=x) ∧ Function.Surjective p := by
  have rt : LinearMap.range t ≤ LinearMap.ker r := by
    intro a ha
    exact (s.exact_reduction ht hr a).mpr ha
  let i := (LinearMap.range t).liftQ r rt
  let p := (s.connecting A' B).codRestrict (LinearMap.ker u) fun b =>
    (s.exact_right A' B hu _).mpr ⟨b,rfl⟩
  refine ⟨i,p,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y
    obtain ⟨a,rfl⟩ := (LinearMap.range t).mkQ_surjective y
    intro h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((s.exact_reduction ht hr a).mp h)
  · intro x
    have w : p x=0 ↔ s.connecting A' B x=0 :=
      ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    rw [w,s.exact_middle _ _ hr]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨(LinearMap.range t).mkQ b,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := (LinearMap.range t).mkQ_surjective y
      exact ⟨a,rfl⟩
  · intro b
    obtain ⟨a,h⟩ := (s.exact_right A' B hu b.val).mp b.property
    exact ⟨a,Subtype.ext h⟩

end Reduction

end Parity
end HigherReconstruction.D5Contact.Formal.Geometry
