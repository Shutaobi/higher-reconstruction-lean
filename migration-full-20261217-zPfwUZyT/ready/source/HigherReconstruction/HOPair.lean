import HigherReconstruction.HJOne
import HigherReconstruction.HJProduct
import HigherReconstruction.GVShift

/-!
# Stable self-syzygy survives ordinary direct sums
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



attribute [local instance] finite_pair
variable {M' N' : Type u} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

theorem both (p : StablePair R M N) (q : StablePair R M' N') :
    ViaFree ((p.b.prodMap q.b).comp (p.a.prodMap q.a) - LinearMap.id) := by
  obtain ⟨F,_,_,_,_,a,b,h⟩ := p.ba
  obtain ⟨G,_,_,_,_,c,d,g⟩ := q.ba
  exact ⟨F × G,inferInstance,inferInstance,inferInstance,inferInstance,
    a.prodMap c,b.prodMap d,fun z => Prod.ext (h z.1) (g z.2)⟩

def join (p : StablePair R M N) (q : StablePair R M' N') :
    StablePair R (M × M') (N × N') :=
  ⟨p.a.prodMap q.a,p.b.prodMap q.b,both p q,both p.symm q.symm⟩

theorem free_trivial [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    ViaFree f :=
  ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,LinearMap.id,f,fun _ => rfl⟩

theorem free_self [Module.Free R M] [Module.Finite R M] : SyzygyFixed R M :=
  ⟨Fin 0 → R,M,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨trivialCover R M⟩,⟨⟨0,0,free_trivial _,free_trivial _⟩⟩⟩

theorem sum_self (p : SyzygyFixed R M) (q : SyzygyFixed R M') :
    SyzygyFixed R (M × M') := by
  obtain ⟨L,F,_,_,_,_,_,_,⟨a⟩,⟨x⟩⟩ := p
  obtain ⟨T,G,_,_,_,_,_,_,⟨b⟩,⟨y⟩⟩ := q
  exact ⟨L × T,F × G,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨pairCover a b⟩,⟨join x y⟩⟩

theorem move_self (e : M ≃ₗ[R] N) (p : SyzygyFixed R M) : SyzygyFixed R N := by
  obtain ⟨L,F,_,_,_,_,_,_,⟨a⟩,⟨x⟩⟩ := p
  exact ⟨L,F,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,⟨transport a e⟩,⟨(StablePair.ofEquiv e.symm).trans x⟩⟩

#print axioms join
#print axioms free_self
#print axioms sum_self
#print axioms move_self

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay

