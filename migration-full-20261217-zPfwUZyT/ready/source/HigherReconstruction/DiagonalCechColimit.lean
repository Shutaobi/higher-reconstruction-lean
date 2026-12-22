import HigherReconstruction.DiagonalTransportTower
import Mathlib.Algebra.Colimit.Module

/-!
# Sequential cochain direct limits and eventual kernel acyclicity

Stagewise kernel cycles need not be boundaries. It suffices to exhibit
primitives in the kernel at a later stage. We use the actual module
colimit, not a hypothesis about the cohomology of a colimit.
-/

namespace HigherReconstruction.DiagonalCech
noncomputable section
open DiagonalTower
universe u v

structure Seq (Λ : Type u) [CommRing Λ] where
  stage : ℕ → Cochain.{u,v} Λ
  move : ∀ i j, i ≤ j → Chain (stage i) (stage j)
  refl : ∀ i n x, (move i i le_rfl).app n x = x
  trans : ∀ i j k (h : i ≤ j) (g : j ≤ k) n x,
    (move j k g).app n ((move i j h).app n x) = (move i k (h.trans g)).app n x

variable {Λ : Type u} [CommRing Λ] {E : Cochain.{u,v} Λ}
namespace Seq
variable (T : Seq.{u,v} Λ)

abbrev part (n : ℤ) (i : ℕ) := (T.stage i).X n
abbrev step (n : ℤ) (i j : ℕ) (h : i ≤ j) : T.part n i →ₗ[Λ] T.part n j := (T.move i j h).app n

instance directed (n : ℤ) : DirectedSystem (T.part n) (fun i j h => ⇑(T.step n i j h)) where
  map_self := fun {i} => T.refl i n
  map_map := fun {k j i} h g => T.trans i j k h g n

abbrev C (n : ℤ) := Module.DirectLimit (T.part n) (T.step n)
def put (n : ℤ) (i : ℕ) : T.part n i →ₗ[Λ] T.C n :=
  Module.DirectLimit.of Λ ℕ (T.part n) (T.step n) i

theorem put_move (n : ℤ) {i j : ℕ} (h : i ≤ j) (x : T.part n i) :
    T.put n j ((T.move i j h).app n x) = T.put n i x :=
  Module.DirectLimit.of_f (f := T.step n) (hij := h) (x := x)

theorem put_zero (n : ℤ) (i : ℕ) (x : T.part n i) (h : T.put n i x = 0) :
    ∃ j, ∃ hij : i ≤ j, (T.move i j hij).app n x = 0 :=
  Module.DirectLimit.of.zero_exact (f := T.step n) h

theorem representative (n : ℤ) (x : T.C n) : ∃ i y, T.put n i y = x :=
  Module.DirectLimit.exists_of x

def colD (n : ℤ) : T.C n →ₗ[Λ] T.C (n+1) :=
  Module.DirectLimit.map (f := T.step n) (f' := T.step (n+1))
    (fun i => (T.stage i).d n) (fun i j h => LinearMap.ext ((T.move i j h).comm n))

theorem colD_put (n : ℤ) (i : ℕ) (x : T.part n i) :
    T.colD n (T.put n i x) = T.put (n+1) i ((T.stage i).d n x) := by
  rw [colD,put,Module.DirectLimit.map_apply_of]
  rfl

def colim : Cochain.{u,v} Λ where
  X := T.C
  d := T.colD
  dd n x := by
    obtain ⟨i,y,rfl⟩ := T.representative n x
    rw [colD_put,colD_put,(T.stage i).dd,map_zero]

end Seq

structure Projection (T : Seq.{u,v} Λ) (E : Cochain.{u,v} Λ) where
  leg : ∀ i, Chain (T.stage i) E
  compatible : ∀ i j (h : i ≤ j) n x, (leg j).app n ((T.move i j h).app n x) = (leg i).app n x

variable {T : Seq.{u,v} Λ}
namespace Projection
variable (p : Projection T E)

def descend (n : ℤ) : T.C n →ₗ[Λ] E.X n :=
  Module.DirectLimit.lift _ _ _ (T.step n) (fun i => (p.leg i).app n)
    (fun i j h x => p.compatible i j h n x)

theorem descend_put (n : ℤ) (i : ℕ) (x : T.part n i) :
    p.descend n (T.put n i x) = (p.leg i).app n x := by
  rw [descend, Seq.put, Module.DirectLimit.lift_of]

def toBase : Chain T.colim E where
  app := p.descend
  comm n x := by
    obtain ⟨i,y,rfl⟩ := T.representative n x
    change E.d n (p.descend n (T.put n i y)) = p.descend (n+1) (T.colD n (T.put n i y))
    rw [descend_put, Seq.colD_put, descend_put, (p.leg i).comm]

def EventuallyExact : Prop :=
  ∀ i n (x : T.part (n+1) i), (T.stage i).d (n+1) x = 0 → (p.leg i).app (n+1) x = 0 →
    ∃ j, ∃ h : i ≤ j, ∃ a, (T.stage j).d n a = (T.move i j h).app (n+1) x ∧ (p.leg j).app n a = 0

theorem cover (onto : ∀ n, Function.Surjective ((p.leg 0).app n))
    (exactAt : p.EventuallyExact) : Cover p.toBase := by
  constructor
  · intro n y
    obtain ⟨x,rfl⟩ := onto n y
    exact ⟨T.put n 0 x,p.descend_put n 0 x⟩
  · intro n z hz hp
    obtain ⟨i,x,rfl⟩ := T.representative (n+1) z
    change T.colD (n+1) (T.put (n+1) i x) = 0 at hz
    change p.descend (n+1) (T.put (n+1) i x) = 0 at hp
    rw [Seq.colD_put] at hz
    rw [descend_put] at hp
    obtain ⟨j,hij,hj⟩ := T.put_zero _ _ _ hz
    obtain ⟨k,hjk,a,ha,ha0⟩ := exactAt j n ((T.move i j hij).app (n+1) x)
      (by rw [(T.move i j hij).comm, hj]) (by rw [p.compatible,hp])
    refine ⟨T.put n k a, ?_, (p.descend_put n k a).trans ha0⟩
    change T.colD n (T.put n k a) = _
    rw [Seq.colD_put,ha,T.put_move,T.put_move]

#print axioms cover
end Projection

end
end HigherReconstruction.DiagonalCech

