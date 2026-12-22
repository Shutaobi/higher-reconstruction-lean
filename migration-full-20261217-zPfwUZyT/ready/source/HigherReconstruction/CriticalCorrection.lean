import HigherReconstruction.Spine
import Mathlib.RingTheory.Jacobson.Radical

/-!
# Realizing simultaneous corrections in the critical layer

Source: Theorem 4.3, manuscript lines 1940–1997.

The inputs are the normalized cochain operations, obstruction vanishing
on the kernel, a chart for the simple components of the bimodule top,
and the effect of adding a cocycle on the unary map. In particular, no
choice of a lift correcting every simple at once is an input.

The construction works with *one* cochain over the original coefficient
module, not merely independent maps on the simple quotients. We use the
coordinate realization of the top as a product over simple projections.
This product is the finite direct sum in the intended application.
-/

namespace HigherReconstruction.Spine.Critical

/-- For 0 → K → M' → top M' → 0, write C,D,E for the ordinary cochains
of degrees d,d+1,d+2 with values in M'. TopC, TopD are the cochains in
the first two of these degrees with values in the top. Vanishing of
HH^{d+1}(E₁,K) is precisely the input kernel_exact in these coordinates. -/
structure Cover (TopC TopD : Type*) [AddCommGroup TopC] [AddCommGroup TopD]
    (dTop : TopC → TopD) where
  C : Type*
  D : Type*
  E : Type*
  [addC : AddCommGroup C]
  [addD : AddCommGroup D]
  [addE : AddCommGroup E]
  d : C →+ D
  next : D →+ E
  p : C →+ TopC
  q : D →+ TopD
  onto : Function.Surjective p
  commutes : ∀ x, q (d x) = dTop (p x)
  square : ∀ x, next (d x) = 0
  kernel_exact : ∀ y, q y = 0 → next y = 0 → ∃ z, p z = 0 ∧ d z = y

attribute [instance] Cover.addC Cover.addD Cover.addE

/-- Lift a top cocycle to a cochain and subtract a primitive in the
kernel, without changing the prescribed top cochain. -/
theorem Cover.lift {TopC TopD : Type*} [AddCommGroup TopC] [AddCommGroup TopD]
    {dTop : TopC → TopD} (L : Cover TopC TopD dTop)
    (x : TopC) (hx : dTop x = 0) : ∃ z, L.p z = x ∧ L.d z = 0 := by
  obtain ⟨a, ha⟩ := L.onto x
  have hq : L.q (L.d a) = 0 := by rw [L.commutes, ha, hx]
  obtain ⟨b, hb, hdb⟩ := L.kernel_exact _ hq (L.square a)
  exact ⟨a - b, by rw [map_sub, ha, hb, sub_zero], by rw [map_sub, hdb, sub_self]⟩

/-- I' ⊕ C' for the source of a block, or I ⊕ C for the target. -/
abbrev Vec (k : Type*) (m q : ℕ) := (Fin m → k) × (Fin q → k)

noncomputable def projectionBasis (k : Type*) [Field k] (m q : ℕ) :
    Module.Basis (Fin m ⊕ Fin q) k (Vec k m q) :=
  (Pi.basisFun k (Fin m)).prod (Pi.basisFun k (Fin q))

/-- Simple label i and projection index j label the components of a
cochain with values in top M'. The actual simple labels will be S × S. -/
abbrev Coordinates {I : Type*} (u q : I → ℕ) (X : I → Type*) :=
  ∀ i, (Fin (u i) ⊕ Fin (q i)) → X i

abbrev Maps (k I : Type*) [Field k] (u v q : I → ℕ) :=
  ∀ i, Vec k (u i) (q i) →ₗ[k] Vec k (v i) (q i)

/-- R.input supplies the cochains. For each simple, ontoImage is
surjectivity of evaluation onto its image *on cocycles*, a definition
of the chosen image coordinates. applyChange is the action of a
degree-d cocycle on an existing lift (Lemma 4.5); unary_change is its
one-component formula against each simple projection. -/
structure Realization {k I : Type*} [Field k] {u v q : I → ℕ}
    (blocks : ∀ i, Block k (u i) (v i) (q i)) (Lift : Type*) where
  X : I → Type*
  Y : I → Type*
  [addX : ∀ i, AddCommGroup (X i)]
  [addY : ∀ i, AddCommGroup (Y i)]
  diff : ∀ i, X i →+ Y i
  eval : ∀ i, X i → (Fin (v i) → k)
  ontoImage : ∀ i w, ∃ x, diff i x = 0 ∧ eval i x = w
  input : Cover (Coordinates u q X) (Coordinates u q Y) (fun x i j => diff i (x i j))
  applyChange : ∀ z, input.d z = 0 → Lift
  unary : Lift → Maps k I u v q
  unary_change : ∀ z hz i j,
    unary (applyChange z hz) i (projectionBasis k (u i) (q i) j) =
      (blocks i).t (projectionBasis k (u i) (q i) j) + (eval i (input.p z i j), 0)

attribute [instance] Realization.addX Realization.addY

section Realization

variable {k I : Type*} [Field k] {u v q : I → ℕ}
    {blocks : ∀ i, Block k (u i) (v i) (q i)} {Lift : Type*}

/-- Realize a whole family of prescribed maps. They need only agree with
the initial maps on the quotient. No invertibility is required here. -/
theorem Realization.prescribe (R : Realization blocks Lift) (g : Maps k I u v q)
    (h : ∀ i x, (g i x - (blocks i).t x).2 = 0) : ∃ F, R.unary F = g := by
  let basis := fun i => projectionBasis k (u i) (q i)
  let change := fun i j => g i (basis i j) - (blocks i).t (basis i j)
  have simple : ∀ i j, ∃ c, R.diff i c = 0 ∧ R.eval i c = (change i j).1 :=
    fun i j => R.ontoImage i _
  let top : Coordinates u q R.X := fun i j => Classical.choose (simple i j)
  have spec (i : I) (j : Fin (u i) ⊕ Fin (q i)) :
      R.diff i (top i j) = 0 ∧ R.eval i (top i j) = (change i j).1 :=
    Classical.choose_spec (simple i j)
  have closed : (fun i j => R.diff i (top i j)) = (0 : Coordinates u q R.Y) :=
    funext fun i => funext fun j => (spec i j).1
  obtain ⟨z, htop, hz⟩ := R.input.lift top closed
  refine ⟨R.applyChange z hz, ?_⟩
  funext i
  apply (projectionBasis k (u i) (q i)).ext
  intro j
  rw [R.unary_change, htop, (spec i j).2]
  have pair : ((change i j).1, (0 : Fin (q i) → k)) = change i j :=
    Prod.ext rfl (h i (basis i j)).symm
  rw [pair]
  exact add_sub_cancel _ _

/-- Simultaneous realization of the block repairs of Theorem 4.3.
Choosing an independent *lift* Fᵢ for each i would not suffice. -/
theorem Realization.all_bijective (R : Realization blocks Lift)
    (h : ∀ i, (blocks i).Repaired) : ∃ F, ∀ i, Function.Bijective (R.unary F i) := by
  let e := fun i => Classical.choose (h i)
  have he : ∀ i x, (e i x - (blocks i).t x).2 = 0 :=
    fun i => (Classical.choose_spec (h i)).1
  obtain ⟨F, hF⟩ := R.prescribe (fun i => (e i).toLinearMap) he
  refine ⟨F, fun i => ?_⟩
  rw [hF]
  exact (e i).bijective

end Realization


/-- The cokernel U of the unary map is finite on the left. Its quotient
V = U/JU is finite on the *right*, as it is finite-dimensional over k.
A nonzero class in V/VJ has a nonzero simple projection. Pulling that
projection back to the source of a block gives a nonzero vector killed
by precomposition with the unary map. This separation is an input from
the split semisimple bimodule description, not an assumption of
surjectivity of the unary map. -/
structure TopTest {k I M N : Type*} [Field k] {u v q : I → ℕ}
    (unary : M → N) (pull : Maps k I u v q) where
  A : Type*
  U : Type*
  V : Type*
  [ringA : Ring A]
  [addU : AddCommGroup U]
  [addV : AddCommGroup V]
  [left : Module A U]
  [right : Module Aᵐᵒᵖ V]
  leftFG : (⊤ : Submodule A U).FG
  rightFG : (⊤ : Submodule Aᵐᵒᵖ V).FG
  cok : N → U
  reduce : U → V
  image : ∀ y, cok y = 0 → ∃ x, unary x = y
  kernel : ∀ y, reduce y = 0 → y ∈ Ring.jacobson A • (⊤ : Submodule A U)
  separates : ∀ y, y ∉ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ V) →
    ∃ i, ∃ x, x ≠ 0 ∧ pull i x = 0

/-- Apply the noncommutative Nakayama lemma first over Aᵒᵖ and then
over A. There is no finite-generation assumption on U as a right module. -/
theorem TopTest.surjective {k I M N : Type*} [Field k] {u v q : I → ℕ}
    {unary : M → N} {pull : Maps k I u v q} (H : TopTest unary pull)
    (injective : ∀ i, Function.Injective (pull i)) : Function.Surjective unary := by
  letI := H.ringA
  letI := H.addU
  letI := H.addV
  letI := H.left
  letI := H.right
  have hV : (⊤ : Submodule H.Aᵐᵒᵖ H.V) = ⊥ := by
    apply H.rightFG.eq_bot_of_le_jacobson_smul
    intro y _
    by_contra hy
    obtain ⟨i, x, hx, hzero⟩ := H.separates y hy
    exact hx (injective i (hzero.trans (map_zero _).symm))
  have hU : (⊤ : Submodule H.A H.U) = ⊥ := by
    apply H.leftFG.eq_bot_of_le_jacobson_smul
    intro y _
    exact H.kernel y ((Submodule.eq_bot_iff _).mp hV _ Submodule.mem_top)
  intro y
  exact H.image y ((Submodule.eq_bot_iff _).mp hU _ Submodule.mem_top)

/-- The data needed for a *direction* of the critical correction.
The index i will be a pair of simple labels. -/
structure Direction {k I : Type*} [Field k] {u v q : I → ℕ}
    (blocks : ∀ i, Block k (u i) (v i) (q i)) {M N Lift : Type*}
    (unary : Lift → M → N) where
  action : Realization blocks Lift
  top : ∀ F, TopTest (unary F) (action.unary F)

theorem Direction.correct {k I : Type*} [Field k] {u v q : I → ℕ}
    {blocks : ∀ i, Block k (u i) (v i) (q i)} {M N Lift : Type*}
    {unary : Lift → M → N} (R : Direction blocks unary)
    (repairs : ∀ i, (blocks i).Repaired) :
    ∃ F, Function.Surjective (unary F) := by
  obtain ⟨F, hF⟩ := R.action.all_bijective repairs
  exact ⟨F, (R.top F).surjective (fun i => (hF i).injective)⟩


/-- Replace the two high-level fields CriticalLift.correct and
CriticalLift.correctRev by the respective cochain and top data. -/
structure LiftData {k S T : Type*} [Field k] (D : Comparison k S T)
    {First Next : Type*} (drop : Next → First) (f : First) where
  M : Type*
  M' : Type*
  Fwd : Type*
  Rev : Type*
  unary : Fwd → M → M'
  revUnary : Rev → M' → M
  forward : Direction (fun i : S × S => D.forward i.1 i.2) unary
  reverse : Direction (fun i : S × S => D.backward i.1 i.2) revUnary
  noetherian : ∀ F G, StableKernels (revUnary G ∘ unary F)
  barInverse : ∀ F, Function.Bijective (unary F) → ∃ y, drop y = f

section ToTower

variable {k S T : Type*} [Field k] {D : Comparison k S T}
    {First Next : Type*} {drop : Next → First} {f : First}

/-- A proof-producing constructor for the exact field needed at the
critical stage of Spine.Postnikov. -/
def LiftData.toCriticalLift (H : LiftData D drop f) : CriticalLift D drop f where
  M := H.M
  M' := H.M'
  Fwd := H.Fwd
  Rev := H.Rev
  unary := H.unary
  revUnary := H.revUnary
  correct h := H.forward.correct (fun i => h i.1 i.2)
  correctRev h := H.reverse.correct (fun i => h i.1 i.2)
  noetherian := H.noetherian
  barInverse := H.barInverse

/-- Main reduction for lines 1940–1997. This proof takes neither
a full extension nor a surjective critical map in either direction. -/
theorem LiftData.extend_of_matrix (H : LiftData D drop f) (h : D.MatrixEq) :
    ∃ y, drop y = f :=
  H.toCriticalLift.extend (D.matrix_iff_multiplicity.mp h)

end ToTower

#print axioms Cover.lift
#print axioms Realization.prescribe
#print axioms Realization.all_bijective
#print axioms TopTest.surjective
#print axioms Direction.correct
#print axioms LiftData.toCriticalLift
#print axioms LiftData.extend_of_matrix

end HigherReconstruction.Spine.Critical

