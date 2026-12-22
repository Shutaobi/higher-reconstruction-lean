import HigherReconstruction.FZFibre

/-!
# An eight-dimensional detector on the zero-parameter D5 diagram

The two long arms run in distinct slots over each bivalent vertex. At
the trivalent vertex the positive and negative detours cancel in the
moment relation, but either detour alone detects the socle path.
Multiplication is composition, with a displayed arrow acting on the
column of its target.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.ForkTest
open Edge
universe u
variable (K : Type u) [CommRing K]
set_option maxHeartbeats 1200000

abbrev End := Module.End K (Fin 8 → K)

def tag : Fin 8 → V := ![0,0,1,1,2,2,3,4]

def e (i : V) : End K where
  toFun x a := if tag a = i then x a else 0
  map_add' x y := by funext a; by_cases h : tag a=i <;> simp [h]
  map_smul' t x := by funext a; by_cases h : tag a=i <;> simp [h]

def r (a b : Fin 8) : End K where
  toFun x j := if j=a then x b else 0
  map_add' x y := by funext j; by_cases h : j=a <;> simp [h]
  map_smul' t x := by funext j; by_cases h : j=a <;> simp [h]

theorem ea (i : V) (x : Fin 8 → K) (j : Fin 8) :
    e K i x j = if tag j = i then x j else 0 := rfl

theorem ra (a b : Fin 8) (x : Fin 8 → K) (j : Fin 8) :
    r K a b x j = if j=a then x b else 0 := rfl

theorem ortho (i j : V) : e K i * e K j = if i=j then e K i else 0 := by
  apply LinearMap.ext
  intro x
  funext a
  by_cases z : i = j
  · subst j
    by_cases h : tag a = i <;> simp [Module.End.mul_apply,ea,h]
  · by_cases h : tag a = i <;> simp [Module.End.mul_apply,ea,h,z]

theorem left (i : V) (a b : Fin 8) (h : tag a = i) :
    e K i * r K a b = r K a b := by
  apply LinearMap.ext
  intro x
  funext j
  by_cases w : j = a
  · subst j
    simp [Module.End.mul_apply,ea,h]
  · simp [Module.End.mul_apply,ea,ra,w]

theorem right (i : V) (a b : Fin 8) (h : tag b = i) :
    r K a b * e K i = r K a b := by
  apply LinearMap.ext
  intro x
  funext j
  simp [Module.End.mul_apply,ea,ra,h]

theorem rr (a b d f : Fin 8) :
    r K a b * r K d f = if b=d then r K a f else 0 := by
  apply LinearMap.ext
  intro x
  funext j
  by_cases z : b=d <;> simp [Module.End.mul_apply,ra,z]

def x : Edge → End K
  | .u₁ => r K 1 3
  | .u₂ => r K 3 5
  | .plus => r K 5 6
  | .minus => -r K 5 7
  | .v₁ => r K 2 0
  | .v₂ => r K 4 2
  | .qplus => r K 6 4
  | .qminus => r K 7 4

def test : Diagram (0 : Weyl.Vec K) (End K) where
  E := e K
  X := x K
  ortho := ortho K
  source a := by
    cases a <;> simp only [x] <;> first
    | exact left K _ _ _ rfl
    | exact (_root_.mul_neg (e K 2) (r K 5 7)).trans (congrArg Neg.neg (left K 2 5 7 rfl))
  target a := by
    cases a <;> simp only [x] <;> first
    | exact right K _ _ _ rfl
    | exact (_root_.neg_mul (r K 5 7) (e K 4)).trans (congrArg Neg.neg (right K 4 5 7 rfl))
  first := by simp [x,rr]
  second := by simp [x,rr]
  fork := by
    simp only [x]
    rw [_root_.neg_mul (r K 5 7) (r K 7 4)]
    simp [rr]
  pos := by simp [x,rr]
  neg := by
    simp only [x]
    rw [_root_.mul_neg (r K 7 4) (r K 5 7)]
    simp [rr]

theorem full : Full (test K) := by
  change e K 0 + e K 1 + e K 2 + e K 3 + e K 4 = 1
  apply LinearMap.ext
  intro v
  funext j
  have ht : tag j = 0 ∨ tag j = 1 ∨ tag j = 2 ∨ tag j = 3 ∨ tag j = 4 := by
    generalize tag j = i
    fin_cases i <;> simp
  rcases ht with h|h|h|h|h <;> simp [ea,h]

#print axioms End
#print axioms tag
#print axioms e
#print axioms r
#print axioms ea
#print axioms ra
#print axioms ortho
#print axioms left
#print axioms right
#print axioms rr
#print axioms x
#print axioms test
#print axioms full
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.ForkTest
