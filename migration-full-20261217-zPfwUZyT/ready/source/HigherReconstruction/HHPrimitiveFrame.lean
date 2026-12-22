import HigherReconstruction.HHPrimitiveRestore

/-!
# §4: coherent towers starting with a fixed lower pair

Frames are padded arrays on the original alphabet, with genuine inverse
equations after projection.  Construction at step n never uses a choice
of full-model map.  The depth record avoids identifying distinct retained
alphabets or casting a Taylor coefficient through a tower of equalities.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k R A B X : Type u} [Field k] [Ring R] [Algebra k R] [AddCommGroup X] [Module k X]
  {q p : ℤ} {M : Model k A R} {N : Model k B R} {D : Actions k R X}


structure Frame (M : Model k A R) (N : Model k B R) (q : ℤ) where
  f : LowerArrow M N q
  g : LowerArrow N M q
  e : f.f [] = 0
  e' : g.f [] = 0
  inv : f.Retracts g
  inv' : g.Retracts f

def Coherent {r : ℤ} (l : LowerArrow M N q) (L : LowerArrow M N r) : Prop :=
  (stage N.g (q+1)).comp (zeroLift N.g r L.f) = zeroLift N.g q l.f

namespace Frame
variable (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (h : q ≤ -1)
  (t : Transition (Cut.model M m h) (Cut.model N n h))
  (s : Transition (Cut.model N n h) (Cut.model M m h))

def fromStage
    (inv : (expand s.f).comp (expand t.f) = LinearMap.id)
    (inv' : (expand t.f).comp (expand s.f) = LinearMap.id) : Frame M N (q-1) where
  f := Cut.padded m n h t
  g := Cut.padded n m h s
  e := Cut.padded_empty m n h t
  e' := Cut.padded_empty n m h s
  inv := Cut.padded_retract m n h t s inv
  inv' := Cut.padded_retract n m h s t inv'

def Advances {r : ℤ} (x : Frame M N q) (y : Frame M N r) : Prop :=
  Coherent x.f y.f ∧ Coherent x.g y.g

def Liftable (x : Frame M N q) (h : q ≤ -1) : Prop :=
  ∃ (F : Cut.Lift x.f h) (G : Cut.Lift x.g h),
    Function.Bijective (topUnary q F.property.grade) ∧
    Function.Bijective (topUnary q G.property.grade)

end Frame

namespace Frame
theorem step (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0) (deep : q ≤ -2) (x : Frame M N q) (lifts : x.Liftable (by omega)) :
    ∃ y : Frame M N (q-1), x.Advances y := by
  have h : q ≤ -1 := by omega
  obtain ⟨F,G,top,_⟩ := lifts
  obtain ⟨u,_,l,r⟩ := Cut.stage_iso m n h x.f x.g deep x.e x.e' x.inv x.inv' F G top
  let y := fromStage m n h (Cut.asStage m n h x.f deep x.e F) u l r
  have keep : Coherent x.f y.f := Cut.padded_lower m n h x.f deep x.e F
  exact ⟨y,keep,reverse_compat x.f x.g y.f y.g x.inv y.inv' keep⟩

end Frame

structure Level (M : Model k A R) (N : Model k B R) (q₀ : ℤ) where
  depth : ℤ
  bound : depth ≤ q₀
  pair : Frame M N depth

/-- The quantified rule will be instantiated separately at the critical
degree and strictly later degrees. It does not supply coherence or any
inverse at the new stage. -/
def HasLifts (M : Model k A R) (N : Model k B R) (q₀ : ℤ) (_deep : q₀ ≤ -2) : Prop :=
  ∀ r, r ≤ q₀ → ∀ x : Frame M N r, ∀ h : r ≤ -1, x.Liftable h

structure Tower (M : Model k A R) (N : Model k B R) (q₀ : ℤ) where
  L : ℕ → Level M N q₀
  starts : (L 0).depth = q₀
  lower : ∀ i, (L (i+1)).depth = (L i).depth - 1
  succ : ∀ i, (L i).pair.Advances (L (i+1)).pair

namespace Tower

theorem build (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
    (deep : q ≤ -2) (advance : HasLifts M N q deep) (x : Frame M N q) :
    ∃ T : Tower M N q, T.L 0 = ⟨q,le_rfl,x⟩ := by
  have next (s : Level M N q) :
      ∃ t : Level M N q, t.depth = s.depth-1 ∧ s.pair.Advances t.pair := by
    have le := s.bound
    obtain ⟨y,h⟩ := Frame.step (q:=s.depth) m n (by omega) s.pair (advance _ le s.pair (by omega))
    exact ⟨⟨s.depth-1,by omega,y⟩,rfl,h⟩
  let L : ℕ → Level M N q := Nat.rec ⟨q,le_rfl,x⟩ fun _ s => (next s).choose
  exact ⟨⟨L,rfl,fun i => (next (L i)).choose_spec.1,fun i => (next (L i)).choose_spec.2⟩,rfl⟩

theorem formula (T : Tower M N q) (i : ℕ) : (T.L i).depth = q-(i:ℤ) := by
  induction i with
  | zero => simpa using T.starts
  | succ i ih => rw [T.lower,ih]; omega

theorem cofinal (T : Tower M N q) (r : ℤ) : ∃ i, (T.L i).depth+1 ≤ r :=
  ⟨(q+1-r).toNat,by rw [T.formula]; omega⟩

end Tower
#print axioms Frame.step
#print axioms Tower.build
#print axioms Tower.cofinal
end HigherReconstruction.HHPrimitive

