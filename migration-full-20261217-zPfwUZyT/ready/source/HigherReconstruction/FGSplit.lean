import HigherReconstruction.FGForward

/-!
# Splitting, splitting off a free summand and direct sums of free covers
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

variable (e : Slice S N F M)

include e in
theorem split [Module.Projective S M] : Nonempty (F ≃ₗ[S] N × M) := by
  obtain ⟨b,hb⟩ := Module.projective_lifting_property e.p LinearMap.id e.onto
  have eq (x) : e.p (b x) = x := LinearMap.congr_fun hb x
  let f := e.i.coprod b
  have ep (z : N × M) : e.p (f z) = z.2 := by
    change e.p (e.i z.1 + b z.2) = _
    rw [map_add,e.zero,eq,zero_add]
  have hi : Function.Injective f := by
    intro x y h
    have hz : x.2 = y.2 := (ep _).symm.trans ((congrArg e.p h).trans (ep _))
    change e.i x.1 + b x.2 = e.i y.1 + b y.2 at h
    rw [hz] at h
    exact Prod.ext (e.inj (add_right_cancel h)) hz
  have ho : Function.Surjective f := by
    intro z
    obtain ⟨n,hn⟩ := (e.exactness (z - b (e.p z))).mp (by rw [map_sub,eq,sub_self])
    exact ⟨(n,e.p z),show e.i n + b (e.p z) = z by rw [hn,sub_add_cancel]⟩
  exact ⟨(LinearEquiv.ofBijective f ⟨hi,ho⟩).symm⟩

def product (f : Slice S Y G X) : Slice S (N × Y) (F × G) (M × X) where
  i := e.i.prodMap f.i
  p := e.p.prodMap f.p
  inj := fun _ _ eq => Prod.ext (e.inj (congrArg Prod.fst eq)) (f.inj (congrArg Prod.snd eq))
  onto := by
    intro z
    obtain ⟨u,hu⟩ := e.onto z.1
    obtain ⟨v,hv⟩ := f.onto z.2
    exact ⟨(u,v),Prod.ext hu hv⟩
  exactness := by
    intro z
    constructor
    · intro eq
      obtain ⟨u,hu⟩ := (e.exactness z.1).mp (congrArg Prod.fst eq)
      obtain ⟨v,hv⟩ := (f.exactness z.2).mp (congrArg Prod.snd eq)
      exact ⟨(u,v),Prod.ext hu hv⟩
    · rintro ⟨w,rfl⟩
      exact Prod.ext (e.zero _) (f.zero _)

variable (f : Slice S N F (M × G))

def snd : Slice S (LinearMap.ker ((LinearMap.snd S M G).comp f.p)) F G :=
  cover _ fun g =>
    let ⟨x,hx⟩ := f.onto (0,g)
    ⟨x,congrArg Prod.snd hx⟩

def fst : Slice S N (LinearMap.ker ((LinearMap.snd S M G).comp f.p)) M where
  i := f.i.codRestrict _ (fun n => by change (f.p (f.i n)).2 = 0;rw [f.zero];rfl)
  p := ((LinearMap.fst S M G).comp f.p).comp (LinearMap.ker _).subtype
  inj := fun _ _ h => f.inj (congrArg Subtype.val h)
  onto := by
    intro m
    obtain ⟨x,hx⟩ := f.onto (m,0)
    exact ⟨⟨x,congrArg Prod.snd hx⟩,congrArg Prod.fst hx⟩
  exactness := by
    intro z
    constructor
    · intro eq
      obtain ⟨n,hn⟩ := (f.exactness z.val).mp (Prod.ext eq z.property)
      exact ⟨n,Subtype.ext hn⟩
    · rintro ⟨n,rfl⟩
      exact congrArg Prod.fst (f.zero n)

#print axioms split
#print axioms product
#print axioms snd
#print axioms fst
end Slice
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

