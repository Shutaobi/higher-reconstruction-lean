import HigherReconstruction.FASequence

/-! Two actual short exact rows ending in the same module.
The two bottom legs jointly generate its middle; their only
relation is the signed graph of the top-left arrow. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice

universe u
variable {R A B J W S : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup J] [Module R J] [AddCommGroup W] [Module R W]
  [AddCommGroup S] [Module R S]

def exactRowsJointMap21 (i : B →ₗ[R] W) (b : J →ₗ[R] W) : (B × J) →ₗ[R] W where
  toFun z := i z.1 + b z.2
  map_add' x y := by
    change i (x.1+y.1) + b (x.2+y.2) = (i x.1 + b x.2) + (i y.1 + b y.2)
    rw [map_add,map_add,add_add_add_comm]
  map_smul' r x := by
    change i (r • x.1) + b (r • x.2) = r • (i x.1 + b x.2)
    rw [map_smul,map_smul,smul_add]

theorem exactRowsJointMap_surjective21
    (top : Slice R A J S) (bot : Slice R B W S) (b : J →ₗ[R] W)
    (hr : ∀ z, bot.p (b z) = top.p z) :
    Function.Surjective (exactRowsJointMap21 bot.i b) := by
  intro w
  obtain ⟨z,hz⟩ := top.onto (bot.p w)
  have hk : bot.p (w-b z) = 0 := by
    rw [map_sub,hr z,hz,sub_self]
  obtain ⟨y,hy⟩ := (bot.exactness (w-b z)).mp hk
  refine ⟨(y,z),?_⟩
  change bot.i y + b z = w
  rw [hy,sub_add_cancel]

theorem exactRowsJointMap_eqZero21
    (top : Slice R A J S) (bot : Slice R B W S)
    (g : A →ₗ[R] B) (b : J →ₗ[R] W)
    (hl : ∀ x, bot.i (g x) = b (top.i x))
    (hr : ∀ z, bot.p (b z) = top.p z) (z : B × J) :
    exactRowsJointMap21 bot.i b z = 0 ↔ ∃ a, z = (- g a, top.i a) := by
  rcases z with ⟨x,y⟩
  change bot.i x + b y = 0 ↔ ∃ a, (x,y) = (- g a, top.i a)
  constructor
  · intro hxy
    have hy : top.p y = 0 := by
      calc
        _ = bot.p (bot.i x + b y) := by rw [map_add,bot.zero x,zero_add,hr y]
        _ = _ := by rw [hxy,map_zero]
    obtain ⟨a,ha⟩ := (top.exactness y).mp hy
    have hx₀ : x + g a = 0 := bot.inj (by
      rw [map_add,hl a,ha,hxy,map_zero])
    have hx : x = - g a := by
      calc
        _ = (x + g a) - g a := (add_sub_cancel_right _ _).symm
        _ = _ := by rw [hx₀,zero_sub]
    exact ⟨a,Prod.ext hx ha.symm⟩
  · rintro ⟨a,h⟩
    have h1 : x = - g a := congrArg Prod.fst h
    have h2 : y = top.i a := congrArg Prod.snd h
    rw [h1,h2,← hl a,map_neg,neg_add_cancel]

#print axioms exactRowsJointMap21
#print axioms exactRowsJointMap_surjective21
#print axioms exactRowsJointMap_eqZero21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
