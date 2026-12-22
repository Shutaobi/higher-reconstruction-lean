import HigherReconstruction.HRFormsCross

/-! Crossing bookkeeping for the two actual terms of the projected
L∞ equation: two degree-zero rows followed by the target bracket, or
a degree-one source bracket in the first slot followed by one row. -/
noncomputable section
namespace HigherReconstruction.HRForms
open Finset
variable {r : ℕ}
set_option maxHeartbeats 700000

abbrev Degrees := List (ℤ × ℤ)
def lieSum (l : Degrees) := (l.map Prod.fst).sum
def formSum (l : Degrees) := (l.map Prod.snd).sum

def block : Degrees → ℤ
  | [] => 0
  | (_,e)::l => e * lieSum l + block l

theorem block_append (l t : Degrees) :
    block (l++t) = block l + block t + formSum l * lieSum t := by
  induction l with
  | nil => simp [block,formSum]
  | cons a l ih =>
    obtain ⟨p,e⟩ := a
    rw [List.cons_append,block,block,ih]
    simp only [lieSum,formSum,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    ring

theorem block_pair (p q e f : ℤ) (t : Degrees) :
    block ((p,e)::(q,f)::t) = e*q + block ((p+q+1,e+f)::t) := by
  simp only [block,lieSum,List.map_cons,List.sum_cons]
  ring

def profile (p e : Fin r → ℤ) := List.ofFn fun i => (p i,e i)

theorem lieSum_profile (p e : Fin r → ℤ) :
    lieSum (profile p e) = ∑ i, p i := by
  induction r with
  | zero => simp [lieSum,profile]
  | succ r ih =>
    rw [profile,List.ofFn_succ,lieSum,List.map_cons,List.sum_cons,Fin.sum_univ_succ]
    exact congrArg (p 0 + ·) (ih (fun i => p i.succ) (fun i => e i.succ))

theorem block_crossing (p e : Fin r → ℤ) :
    block (profile p e) = crossing p e := by
  induction r with
  | zero => simp [block,profile,crossing]
  | succ r ih =>
    let t := fun i : Fin r => p i.succ
    let u := fun i : Fin r => e i.succ
    rw [profile,List.ofFn_succ,block]
    change e 0 * lieSum (profile t u) + block (profile t u) = _
    rw [lieSum_profile,ih]
    conv_rhs => rw [crossing,Fin.sum_univ_succ]
    have h₀ : post p 0 = ∑ i, t i := by simp [post,Fin.sum_univ_succ,t]
    have h₁ (i : Fin r) : post p i.succ = post t i := by simp [post,Fin.sum_univ_succ,t]
    simp only [h₀,h₁,crossing,u]

def outgoingCross (l t : Degrees) : ℤ := block l + block t + formSum l * lieSum t

def incomingCross (l t : Degrees) : ℤ :=
  match l with
  | [(p,e),(q,f)] => e*q + block ((p+q+1,e+f)::t)
  | _ => block (l++t)

theorem outgoing_exact (l t : Degrees) : outgoingCross l t = block (l++t) :=
  (block_append l t).symm

theorem incoming_exact (l t : Degrees) : incomingCross l t = block (l++t) := by
  rcases l with _|⟨⟨p,e⟩,_|⟨⟨q,f⟩,_|⟨z,l⟩⟩⟩
  · rfl
  · rfl
  · exact (block_pair p q e f t).symm
  · rfl

#print axioms block_pair
#print axioms block_crossing
#print axioms outgoing_exact
#print axioms incoming_exact
end HigherReconstruction.HRForms
end
