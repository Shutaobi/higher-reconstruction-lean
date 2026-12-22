import HigherReconstruction.ContactOddLaurentProject

/-! The even-power restriction–projection commutes with the actual
graded Hochschild differential, term by term on homogeneous word
coordinates. The first-term Koszul exponent is retained explicitly. -/

noncomputable section
namespace HigherReconstruction.ContactFormal.OddLaurent

open Finset
variable {k A B : Type*} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

def merge {A : Type*} [Mul A] {n : ℕ} (x : Fin (n+1) → A) (i : Fin n) (j : Fin n) : A :=
  if j < i then x j.castSucc
  else if j = i then x i.castSucc * x i.succ
  else x j.succ

theorem merge_map {n : ℕ} (f : A →ₗ[k] B) (hm : ∀ a b, f (a*b) = f a*f b)
    (x : Fin (n+1) → A) (i : Fin n) :
    merge (fun j => f (x j)) i = fun j => f (merge x i j) := by
  funext j
  by_cases hi : j < i <;> by_cases he : j=i <;> simp [merge,hi,he,hm]

/-- The first coordinate has homogeneous degree g; the cochain's
internal degree is d. Tuples are the ordinary (not suspended) inputs. -/
def δ {n : ℕ} (d g : ℤ) (f : (Fin n → A) → A) (x : Fin (n+1) → A) : A :=
  ((-1:k)^(d*g)) • (x 0 * f (fun i => x i.succ)) +
  (∑ i : Fin n, ((-1:k)^(i.val+1)) • f (merge x i)) +
  ((-1:k)^(n+1)) • (f (fun i => x i.castSucc) * x (Fin.last n))

def restrictProject (emb : A →ₗ[k] B) (pr : B →ₗ[k] A)
    {n : ℕ} (f : (Fin n → B) → B) (x : Fin n → A) : A :=
  pr (f (fun i => emb (x i)))

theorem δ_restrictProject (emb : A →ₗ[k] B) (pr : B →ₗ[k] A)
    (hm : ∀ a b, emb (a*b) = emb a*emb b)
    (left : ∀ a b, pr (emb a*b) = a*pr b)
    (right : ∀ b a, pr (b*emb a) = pr b*a)
    {n : ℕ} (d g : ℤ) (f : (Fin n → B) → B) (x : Fin (n+1) → A) :
    restrictProject emb pr (δ (k:=k) d g f) x =
      δ (k:=k) d g (restrictProject emb pr f) x := by
  unfold restrictProject δ
  simp only [map_add,map_smul,map_sum,left,right]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => by rw [merge_map emb hm])

theorem δ_evenDown {n : ℕ} (d g : ℤ)
    (f : (Fin n → L k) → L k) (x : Fin (n+1) → L k) :
    restrictProject double evenDown (δ (k:=k) d g f) x =
      δ (k:=k) d g (restrictProject double evenDown f) x :=
  δ_restrictProject double evenDown double_mul evenDown_left evenDown_right d g f x

#print axioms δ_restrictProject
#print axioms δ_evenDown
end HigherReconstruction.ContactFormal.OddLaurent
