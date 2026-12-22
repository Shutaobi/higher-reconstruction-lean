import HigherReconstruction.HRMarkedCFActualArcFixedSeparate31

/-! State of the original source stock and body after any literal
prefix; a genuinely live total word has a live suffix in that exact
state. No positivity is added to the actual zero branch. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {I : Type} [DecidableEq I] {b m : ℕ}

def cfActualArcStockAfter31 (s : Axis b I → ℕ) :
    List (CFActualColouredArc31 b m I) → (Axis b I → ℕ)
  | [] => s
  | a::l => cfActualArcStockAfter31 (remaining s (a.1.1,a.2)) l

def cfActualArcBodyAfter31 (d : Vertex b m → ℤ) :
    List (CFActualColouredArc31 b m I) → (Vertex b m → ℤ)
  | [] => d
  | a::l => cfActualArcBodyAfter31 (cfActualArcBody31 a.1 a.2 d) l

theorem cfActualArcStockAfter_small31 [Fintype I] (s : Axis b I → ℕ) (hs : Small s)
    (l : List (CFActualColouredArc31 b m I)) : Small (cfActualArcStockAfter31 s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih => exact ih _ (hs.step (a.1.1,a.2))

theorem cfActualArcWordExponent_append31 (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (l r : List (CFActualColouredArc31 b m I)) :
    cfActualArcWordExponent31 s d (l++r) = cfActualArcWordExponent31 s d l +
      cfActualArcWordExponent31 (cfActualArcStockAfter31 s l) (cfActualArcBodyAfter31 d l) r := by
  induction l generalizing s d with
  | nil => rw [List.nil_append,cfActualArcWordExponent31,cfActualArcStockAfter31,cfActualArcBodyAfter31,zero_add]
  | cons a l ih =>
    rw [List.cons_append,cfActualArcWordExponent31,cfActualArcWordExponent31,
      cfActualArcStockAfter31,cfActualArcBodyAfter31,ih]
    exact (add_assoc _ _ _).symm

theorem cfActualArcConsumeSuffix_live31 [Fintype I] (s : Axis b I → ℕ) (l r : List (CFActualColouredArc31 b m I))
    (hh : consume s (cfActualArcSites31 (l++r)) ≠ 0) :
    consume (cfActualArcStockAfter31 s l) (cfActualArcSites31 r) ≠ 0 := by
  induction l generalizing s with
  | nil => exact hh
  | cons a l ih =>
    refine ih (remaining s (a.1.1,a.2)) (fun h0 => hh ?_)
    change s (a.1.1,a.2) * consume (remaining s (a.1.1,a.2)) (cfActualArcSites31 (l++r)) = 0
    rw [h0,Nat.mul_zero]

theorem cfActualRemaining_comm31 {W : Type} [DecidableEq W] (s : W → ℕ) (a f : W) :
    remaining (remaining s a) f = remaining (remaining s f) a := by
  funext z
  by_cases hf : a=f
  · rw [hf]
  · by_cases h : z=a <;> by_cases j : z=f <;> simp [remaining,h,j,hf,Ne.symm hf]

theorem cfActualArcConsume_swap31 [Fintype I] (s : Axis b I → ℕ)
    (l r : List (CFActualColouredArc31 b m I)) (a f : CFActualColouredArc31 b m I) :
    consume s (cfActualArcSites31 (l++a::f::r)) = consume s (cfActualArcSites31 (l++f::a::r)) := by
  letI : BEq (Axis b I) := instBEqOfDecidableEq
  let j : CFActualColouredArc31 b m I → Axis b I := fun a => (a.1.1,a.2)
  have pp : (l++a::f::r).Perm (l++f::a::r) := (List.Perm.swap f a r).append_left l
  have ht : matchesAll s (cfActualArcSites31 (l++a::f::r)) ↔
      matchesAll s (cfActualArcSites31 (l++f::a::r)) := by
    constructor
    · intro h q
      exact ((pp.map j).count_eq q).symm.trans (h q)
    · intro h q
      exact ((pp.map j).count_eq q).trans (h q)
  rw [consume_formula,consume_formula,ht]

#print axioms cfActualArcStockAfter_small31
#print axioms cfActualArcWordExponent_append31
#print axioms cfActualArcConsumeSuffix_live31
#print axioms cfActualRemaining_comm31
#print axioms cfActualArcConsume_swap31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
