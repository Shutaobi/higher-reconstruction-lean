import HigherReconstruction.HRFormsMixed
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Complete a system of levelwise compatible Taylor rows. No commutation
of tensor product with inverse limits is required, and in particular no
uniform bound on polynomial degree occurs. The weight-window instance
is provided separately, so the proofs below apply to the chosen rows
without expanding their (large) normalized cochain quotients. -/
noncomputable section
namespace HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct
set_option maxHeartbeats 800000
variable {k : Type} [Field k] {r b m n l : ℕ}

structure Tower (k : Type) [Field k] where
  G : ℕ → Type
  [group : ∀ m, AddCommGroup (G m)]
  [module : ∀ m, Module k (G m)]
  down : ∀ a b, a ≤ b → G b →ₗ[k] G a

attribute [instance] Tower.group Tower.module

structure Row (k : Type) [Field k] (r : ℕ) where
  source : Fin r → Tower k
  target : Tower k
  raw : ∀ m, MultilinearMap k (fun i => (source i).G m) (target.G m)
  lower : ∀ {a b} (h : a ≤ b) x,
    target.down a b h (raw b x) = raw a (fun i => (source i).down a b h (x i))

namespace Tower
variable (G : Tower k)
variable {U : Type} [AddCommGroup U] [Module k U]

abbrev Limit (U : Type) [AddCommGroup U] [Module k U] := ↥(coherent G.G G.down U)

theorem in_piece (S : Submodule k U) (x : G.Limit U)
    (hx : ∀ m, x.val m ∈ LinearMap.range (S.subtype.lTensor (G.G m))) :
    ∃! y : G.Limit S, changeForm G.G G.down S.subtype y = x := by
  obtain ⟨s,hs⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  refine ⟨changeForm G.G G.down s x,?_,?_⟩
  · apply Subtype.ext
    funext m
    obtain ⟨z,hz⟩ := hx m
    rw [changeForm_at,changeForm_at,← hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul v a =>
      have he : s (S.subtype a) = a := DFunLike.congr_fun hs a
      rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,he]
  · intro z hz
    rw [← hz,changeForm_comp,hs,changeForm_id]

def pureSection (z : ∀ m, G.G m) (h : ∀ i j hij, G.down i j hij (z j) = z i)
    (u : U) : G.Limit U :=
  ⟨fun m => z m ⊗ₜ[k] u,fun i j hij => by rw [LinearMap.rTensor_tmul,h i j hij]⟩

#print axioms in_piece
end Tower

namespace Row
variable (F : Row k r) (p e : Fin r → ℤ)

abbrev Inputs (n : ℕ) (i : Fin r) := (F.source i).Limit (piece k n (e i))

abbrev Outputs (n : ℕ) := F.target.Limit (Forms k n)

def level (m n : ℕ) := signed p e (F.raw m) n

theorem level_drop (hm : m ≤ b) (x : ∀ i, Mixed k (fun i => (F.source i).G b) e n i) :
    (F.target.down m b hm).rTensor (Forms k n) (F.level p e b n x) =
      F.level p e m n (fun i => ((F.source i).down m b hm).rTensor (piece k n (e i)) (x i)) :=
  signed_post p e (F.raw b) (F.raw m) (fun i => (F.source i).down m b hm)
    (F.target.down m b hm) (F.lower hm) x

def complete (n : ℕ) : MultilinearMap k (F.Inputs e n) (F.Outputs n) :=
  (MultilinearMap.pi (M₁:=F.Inputs e n) (M':=fun m => F.target.G m ⊗[k] Forms k n)
    fun m => (F.level p e m n).compLinearMap (fun i =>
      project (U:=↥(piece k n (e i))) (F.source i).G (F.source i).down m)).codRestrict
      (coherent F.target.G F.target.down (Forms k n)) (by
        intro x m b hm
        change (F.target.down m b hm).rTensor (Forms k n) (F.level p e b n (fun i => (x i).val b)) =
          F.level p e m n (fun i => (x i).val m)
        rw [level_drop]
        exact congrArg (F.level p e m n) (funext fun i => (x i).property m b hm))

theorem complete_at (x : ∀ i, F.Inputs e n i) (m : ℕ) :
    (F.complete p e n x).val m = F.level p e m n (fun i => (x i).val m) := rfl

theorem complete_pure (x : ∀ i m, (F.source i).G m)
    (hx : ∀ i a b hab, (F.source i).down a b hab (x i b) = x i a)
    (a : ∀ i, piece k n (e i)) (m : ℕ) :
    (F.complete p e n (fun i => (F.source i).pureSection (x i) (hx i) (a i))).val m =
    atom p e (F.raw m (fun i => x i m)) (fun i => (a i).val) :=
  signed_pure p e (F.raw m) (fun i => x i m) a

theorem complete_degree (x : ∀ i, F.Inputs e n i) :
    ∃! y : F.target.Limit (piece k n (∑ i, e i)),
      changeForm F.target.G F.target.down (piece k n (∑ i, e i)).subtype y =
        F.complete p e n x := by
  apply Tower.in_piece
  exact fun m => signed_degree p e (F.raw m) (n:=n) (fun i => (x i).val m)

theorem complete_pull (θ : Fin (l+1) → Fin (n+1)) (x : ∀ i, F.Inputs e n i) :
    changeForm F.target.G F.target.down (pull k θ).toLinearMap (F.complete p e n x) =
      F.complete p e l (fun i => changeForm (U:=↥(piece k n (e i))) (V:=↥(piece k l (e i))) (F.source i).G (F.source i).down
        (pullPiece k θ (e i)) (x i)) :=
  Subtype.ext (funext fun m => signed_pull p e (F.raw m) θ (fun i => (x i).val m))

theorem complete_d (x : ∀ i, F.Inputs e n i) :
    Weight.χ k (∑ i, p i) • changeForm F.target.G F.target.down
      (d k n) (F.complete p e n x) =
      ∑ i, Weight.χ k (pre (p+e) i + p i) • F.complete p (bump e i) n
        (fun j => changeForm (U:=↥(piece k n (e j))) (V:=↥(piece k n (bump e i j))) (F.source j).G (F.source j).down (atSlot k n e i j) (x j)) := by
  have eq : ∀ z w : F.Outputs n,
      (∀ m, project F.target.G F.target.down m z = project F.target.G F.target.down m w) →
        z = w := fun _ _ h => Subtype.ext (funext h)
  apply eq
  intro m
  simp only [map_smul,map_sum]
  exact signed_d p e (F.raw m) (n:=n) (fun i => (x i).val m)

theorem level_unique (A : MultilinearMap k (Mixed k (fun i => (F.source i).G m) e n)
    (F.target.G m ⊗[k] Forms k n))
    (hA : ∀ (x : ∀ i, (F.source i).G m) (a : ∀ i, piece k n (e i)),
      A (fun i => x i ⊗ₜ[k] a i) = atom p e (F.raw m x) (fun i => (a i).val)) :
    A = F.level p e m n := by
  apply extSlots
  intro x a
  exact (hA x a).trans (signed_pure p e (F.raw m) x a).symm

#print axioms level_drop
#print axioms complete
#print axioms complete_at
#print axioms complete_pure
#print axioms complete_degree
#print axioms complete_pull
#print axioms complete_d
#print axioms level_unique
end Row
end HigherReconstruction.HRForms
end
