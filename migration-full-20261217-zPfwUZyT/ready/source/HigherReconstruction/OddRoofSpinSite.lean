import HigherReconstruction.OddRoofSpinRead
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

namespace Bar

def site (X : Fin (2+b) → A) (j : Fin (1+b)) : ThreePieces A :=
  ((List.ofFn X).take j.val, [blockAt 2 j X 0,blockAt 2 j X 1],
    (List.ofFn X).drop (j.val+2))

theorem site_length (X : Fin (2+b) → A) (j : Fin (1+b)) :
    (site X j).1.length = j.val := by
  rw [site,List.length_take,List.length_ofFn,min_eq_left (by omega)]

theorem site_mem (X : Fin (2+b) → A) (j : Fin (1+b)) :
    site X j ∈ insertionSites (List.ofFn X) := by
  apply mem_insertionSites.mpr
  refine ⟨?_,List.cons_ne_nil _ _⟩
  have h : j.val < (List.ofFn X).length := by rw [List.length_ofFn]; omega
  have h' : j.val+1 < (List.ofFn X).length := by rw [List.length_ofFn]; omega
  have e := List.drop_eq_getElem_cons h
  rw [List.drop_eq_getElem_cons h',List.getElem_ofFn,List.getElem_ofFn] at e
  rw [(neighboring j X).1,(neighboring j X).2,List.append_assoc]
  change _ ++ (_ :: _ :: _) = _
  exact (congrArg ((List.ofFn X).take j.val ++ ·) e.symm).trans (List.take_append_drop _ _)

theorem site_unique (X : Fin (2+b) → A) (p : ThreePieces A)
    (hp : p ∈ insertionSites (List.ofFn X)) (hm : p.2.1.length = 2) :
    ∃ j : Fin (1+b), site X j = p := by
  rcases p with ⟨l,m,r⟩
  have e := (mem_insertionSites.mp hp).1
  change m.length = 2 at hm
  have size := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_ofFn] at size
  let j : Fin (1+b) := ⟨l.length,by omega⟩
  refine ⟨j,?_⟩
  have h := (mem_insertionSites.mp (site_mem X j)).1.trans e.symm
  have hlen : (site X j).1.length = l.length := site_length X j
  have hlen' : (site X j).2.1.length = m.length := hm.symm
  obtain ⟨hl,hr⟩ := List.append_inj h (by
    rw [List.length_append,List.length_append]
    exact congrArg₂ Nat.add hlen hlen')
  obtain ⟨ha,hb⟩ := List.append_inj hl hlen
  exact Prod.ext ha (Prod.ext hb hr)

theorem site_inj (X : Fin (2+b) → A) : Function.Injective (site X) := by
  intro i j h
  exact Fin.ext ((site_length X i).symm.trans ((congrArg (fun p => p.1.length) h).trans
    (site_length X j)))

theorem site_sum {B : Type} [AddCommMonoid B] (X : Fin (2+b) → A)
    (f : ThreePieces A → B) (h : ∀ p : ThreePieces A, p.2.1.length ≠ 2 → f p = 0) :
    ((insertionSites (List.ofFn X)).map f).sum = ∑ j, f (site X j) := by
  rw [← List.sum_toFinset f (insertionSites_nodup _)]
  rw [← sum_image (f:=f) (site_inj X).injOn]
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact List.mem_toFinset.mpr (site_mem X i)
  intro p hp hn
  apply h
  intro hlen
  obtain ⟨i,e⟩ := site_unique X p (List.mem_toFinset.mp hp) hlen
  exact hn (mem_image.mpr ⟨i,mem_univ _,e⟩)

#print axioms site_length
#print axioms site_mem
#print axioms site_unique
#print axioms site_inj
#print axioms site_sum
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
