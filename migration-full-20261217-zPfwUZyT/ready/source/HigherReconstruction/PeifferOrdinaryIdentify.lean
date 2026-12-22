import HigherReconstruction.PeifferOrdinaryThree
import HigherReconstruction.PeifferOrdinaryTransport

/-! # HH³ identification, including boundaries and prescribed transport -/
noncomputable section
namespace HigherReconstruction.FixedPhi
namespace Ordinary

variable {k C D A B M N : Type*} [Field k] [CommRing C] [CommRing D]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N] [Module C M] [Module D N]

variable [SMulCommClass C k M] [SMulCommClass D k N]

section
variable (a : Actions k C A M)

theorem unpack_cycle (x : cycles a 3) : a.Cycle (unpack3 x.val) := by
  have h : Normal k x.val := x.property.1.1
  have e : d a x.val = 0 := x.property.2
  refine ⟨fun u u' v w => h.add [] [v,w] u u',fun u v v' w => h.add [u] [w] v v',
    fun u v w w' => h.add [u,v] [] w w',fun r u v w => h.smul [] [v,w] r u,
    fun r u v w => h.smul [u] [w] r v,fun r u v w => h.smul [u,v] [] r w,
    fun v w => h.one [] [v,w],fun u w => h.one [u] [w],fun u v => h.one [u,v] [],?_⟩
  intro u v w z
  rw [← d_three,e]
  rfl

def toCycle : cycles a 3 →ₗ[C] a.cycles where
  toFun x := ⟨unpack3 x.val,unpack_cycle a x⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def fromCycle (g : a.cycles) : cycles a 3 := by
  refine ⟨pack3 g.val,⟨normal_pack3 a g.property,pure3 g.val⟩,?_⟩
  change d a (pack3 g.val) = 0
  apply closed4 (delta_pure a (pure3 g.val))
  intro x y z w
  exact (d_three a (pack3 g.val) x y z w).trans (g.property.closed x y z w)

theorem bound_comparison (x : cycles a 3) :
    x ∈ bounds a 3 ↔ toCycle a x ∈ a.boundaries := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨unpack2 f,normal2 hf.1,?_⟩
    change d a f = x.val at he
    funext u v w
    exact (d_two a f u v w).symm.trans (congrFun he [u,v,w])
  · rintro ⟨f,hf,he⟩
    refine ⟨pack2 f,⟨normal_pack2 hf,pure2 f⟩,?_⟩
    change d a (pack2 f) = x.val
    apply ext3 (delta_pure a (pure2 f)) x.property.1.2
    intro u v w
    exact (d_two a (pack2 f) u v w).trans (congrArg (fun g => g u v w) he)

def onThree : HH a 3 →ₗ[C] a.HH3 :=
  (bounds a 3).mapQ a.boundaries (toCycle a) (fun x hx => (bound_comparison a x).mp hx)

theorem bijective : Function.Bijective (onThree a) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x
    obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective (bounds a 3) x
    intro h
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((bound_comparison a g).mpr
      ((Submodule.Quotient.mk_eq_zero _).mp h))
  · intro x
    obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective a.boundaries x
    exact ⟨classOf a 3 (fromCycle a g),rfl⟩

def three : HH a 3 ≃ₗ[C] a.HH3 := LinearEquiv.ofBijective (onThree a) (bijective a)

theorem three_class (x : cycles a 3) :
    three a (classOf a 3 x) = a.kappa (toCycle a x) := rfl

end
variable {a : Actions k C A M} {b : Actions k D B N} {φ : A ≃ₐ[k] B}
  (t : Change a b φ)

theorem three_natural (x : HH a 3) :
    three b (transportEquiv t 3 x) = t.transportEquiv (three a x) := by
  obtain ⟨g,rfl⟩ := Submodule.mkQ_surjective (bounds a 3) x
  rfl

theorem three_ternary (g : a.cycles) :
    three b (transportEquiv t 3 (classOf a 3 (fromCycle a g))) = b.kappa (t.pushCycle g) := rfl

#print axioms bound_comparison
#print axioms three
#print axioms three_natural
#print axioms three_ternary
end Ordinary
end HigherReconstruction.FixedPhi

