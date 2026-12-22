import HigherReconstruction.GVStable
import HigherReconstruction.FGPull

/-!
# Covers for actual direct sums and for transported modules
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay
open FiniteQuotient FiniteQuotient.Recognition.Periodic
universe u
variable {R M N L P Q : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]
variable {V : Type} {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
set_option maxHeartbeats 1400000



variable {M' N' P' : Type u} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] [AddCommGroup P'] [Module R P']

def pairCover (a : Slice R N P M) (b : Slice R N' P' M') :
    Slice R (N × N') (P × P') (M × M') where
  i := a.i.prodMap b.i
  p := a.p.prodMap b.p
  inj := fun x y h => Prod.ext (a.inj (congrArg Prod.fst h)) (b.inj (congrArg Prod.snd h))
  onto := by
    intro y
    obtain ⟨u,hu⟩ := a.onto y.1
    obtain ⟨v,hv⟩ := b.onto y.2
    exact ⟨(u,v),Prod.ext hu hv⟩
  exactness := by
    intro y
    constructor
    · intro h
      obtain ⟨u,hu⟩ := (a.exactness y.1).mp (congrArg Prod.fst h)
      obtain ⟨v,hv⟩ := (b.exactness y.2).mp (congrArg Prod.snd h)
      exact ⟨(u,v),Prod.ext hu hv⟩
    · rintro ⟨z,rfl⟩
      exact Prod.ext (a.zero z.1) (b.zero z.2)

def transport (a : Slice R N P M) (e : M ≃ₗ[R] M') : Slice R N P M' where
  i := a.i
  p := e.toLinearMap.comp a.p
  inj := a.inj
  onto := e.surjective.comp a.onto
  exactness z := (map_eq_zero_iff e e.injective).trans (a.exactness z)

def trivialCover (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    Slice R (Fin 0 → R) M M where
  i := 0
  p := LinearMap.id
  inj := fun _ _ _ => Subsingleton.elim _ _
  onto := Function.surjective_id
  exactness := fun z => ⟨fun h => ⟨0,h.symm⟩,by rintro ⟨_,rfl⟩;rfl⟩

#print axioms pairCover
#print axioms transport
#print axioms trivialCover

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

