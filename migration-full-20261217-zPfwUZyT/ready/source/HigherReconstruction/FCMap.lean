import HigherReconstruction.FCBound

/-!
# The comparison surjection onto the first syzygy of a regular-element quotient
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


namespace Cut
variable {x : S} (t : Cut x M X) (e : Slice S N F M)

def bundle (p : G →ₗ[S] N) : (G × F) →ₗ[S] LinearMap.ker (t.p.comp e.p) :=
  ((e.i.comp p).coprod (LinearMap.lsmul S F x)).codRestrict _
    (fun z => by
      change t.p (e.p (e.i (p z.1) + x • z.2)) = 0
      rw [map_add,e.zero,zero_add,map_smul,←t.mul,t.zero])

theorem bundle_apply (p : G →ₗ[S] N) (z : G × F) :
    (t.bundle e p z).val = e.i (p z.1) + x • z.2 := rfl

theorem bundle_onto (p : G →ₗ[S] N) (hp : Function.Surjective p) :
    Function.Surjective (t.bundle e p) := by
  intro z
  obtain ⟨n,w,hw⟩ := t.lift_over e z
  obtain ⟨y,rfl⟩ := hp n
  exact ⟨(y,w),Subtype.ext hw⟩

def start : Slice S N (N × F) (LinearMap.ker (t.p.comp e.p)) where
  i := (LinearMap.lsmul S N x).prod (-e.i)
  p := t.bundle e LinearMap.id
  inj := by
    intro a b h
    exact e.inj (neg_injective (congrArg Prod.snd h))
  onto := t.bundle_onto e LinearMap.id (fun z => ⟨z,rfl⟩)
  exactness := by
    rintro ⟨n,f⟩
    constructor
    · intro h
      obtain ⟨u,h₁,h₂⟩ := t.relation e n f (congrArg Subtype.val h)
      exact ⟨u,Prod.ext h₁.symm h₂.symm⟩
    · rintro ⟨u,hu⟩
      have hn : x • u = n := congrArg Prod.fst hu
      have hf : -e.i u = f := congrArg Prod.snd hu
      apply Subtype.ext
      change e.i n + x • f = 0
      rw [←hn,←hf,map_smul,smul_neg,add_neg_cancel]

variable (u : Cut x N Y) (p : G →ₗ[S] N)

theorem next_kernel (hp : Function.Surjective p) :
    Nonempty (Slice S (LinearMap.ker (u.p.comp p)) (G × F) (LinearMap.ker (t.p.comp e.p))) := by
  let H := LinearMap.ker (u.p.comp p)
  obtain ⟨b,hb⟩ := u.toSlice.factor (p.comp H.subtype) (fun z => z.property)
  have eq (z : H) : x • b z = p z.val := by rw [←u.mul];exact hb z
  let j : H →ₗ[S] G × F := H.subtype.prod (-(e.i.comp b))
  refine ⟨⟨j,t.bundle e p,fun a c h => Subtype.ext (congrArg Prod.fst h),t.bundle_onto e p hp,?_⟩⟩
  intro z
  constructor
  · intro h
    obtain ⟨w,hw,hz⟩ := t.relation e (p z.1) z.2 (congrArg Subtype.val h)
    have he : z.1 ∈ H := (u.exact_cut _).mpr ⟨w,hw.symm⟩
    let v : H := ⟨z.1,he⟩
    have hv : b v = w := u.regular ((eq v).trans hw)
    exact ⟨v,Prod.ext rfl (show -e.i (b v) = z.2 by rw [hv,hz])⟩
  · rintro ⟨v,rfl⟩
    apply Subtype.ext
    change e.i (p v.val) + x • (-e.i (b v)) = 0
    rw [←eq,map_smul,smul_neg,add_neg_cancel]

#print axioms bundle_onto
#print axioms start
#print axioms next_kernel
end Cut
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

