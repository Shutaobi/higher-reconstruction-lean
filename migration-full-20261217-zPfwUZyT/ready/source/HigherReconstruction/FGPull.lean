import HigherReconstruction.FGSplit

/-!
# Schanuel comparison of two actual projective presentations
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open IsLocalRing
open scoped Classical
universe u
variable {S M N F G X Y Z : Type u} [CommRing S] [AddCommGroup M] [Module S M]
  [AddCommGroup N] [Module S N] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module S G] [AddCommGroup X] [Module S X]
  [AddCommGroup Y] [Module S Y] [AddCommGroup Z] [Module S Z]


namespace Slice
variable (e : Slice S N F M) (f : Slice S Y G M)

abbrev pb := LinearMap.ker ((e.p.comp (LinearMap.fst S F G)) - f.p.comp (LinearMap.snd S F G))

theorem pb_eq (x : e.pb f) : e.p x.val.1 = f.p x.val.2 :=
  sub_eq_zero.mp x.property

def right : Slice S N (e.pb f) G where
  i := ((LinearMap.inl S F G).comp e.i).codRestrict _ (fun n => by
    change e.p (e.i n) - f.p 0 = 0
    rw [e.zero,map_zero,sub_zero])
  p := (LinearMap.snd S F G).comp (e.pb f).subtype
  inj := fun x y he => e.inj (congrArg (fun z : e.pb f => z.val.1) he)
  onto := by
    intro g
    obtain ⟨x,hx⟩ := e.onto (f.p g)
    exact ⟨⟨(x,g),sub_eq_zero.mpr hx⟩,rfl⟩
  exactness := by
    intro z
    constructor
    · intro h
      have hz : z.val.2 = 0 := h
      obtain ⟨n,hn⟩ := (e.exactness z.val.1).mp (by rw [pb_eq e f z,hz,map_zero])
      exact ⟨n,Subtype.ext (Prod.ext hn hz.symm)⟩
    · rintro ⟨x,rfl⟩;rfl

def left : Slice S Y (e.pb f) F where
  i := ((LinearMap.inr S F G).comp f.i).codRestrict _ (fun n => by
    change e.p 0 - f.p (f.i n) = 0
    rw [f.zero,map_zero,sub_zero])
  p := (LinearMap.fst S F G).comp (e.pb f).subtype
  inj := fun x y he => f.inj (congrArg (fun z : e.pb f => z.val.2) he)
  onto := by
    intro x
    obtain ⟨g,hg⟩ := f.onto (e.p x)
    exact ⟨⟨(x,g),sub_eq_zero.mpr hg.symm⟩,rfl⟩
  exactness := by
    intro z
    constructor
    · intro h
      have hz : z.val.1 = 0 := h
      obtain ⟨n,hn⟩ := (f.exactness z.val.2).mp (by rw [←pb_eq e f z,hz,map_zero])
      exact ⟨n,Subtype.ext (Prod.ext hz.symm hn)⟩
    · rintro ⟨x,rfl⟩;rfl

include e f in
theorem schanuel [Module.Projective S F] [Module.Projective S G] :
    Nonempty ((N × G) ≃ₗ[S] (Y × F)) := by
  obtain ⟨g⟩ := (e.right f).split
  obtain ⟨h⟩ := (e.left f).split
  exact ⟨g.symm.trans h⟩

#print axioms right
#print axioms left
#print axioms schanuel
end Slice
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

