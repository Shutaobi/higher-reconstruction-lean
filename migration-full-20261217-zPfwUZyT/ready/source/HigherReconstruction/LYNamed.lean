import HigherReconstruction.LXHom
import HigherReconstruction.LVPull

/-! The strictly unital transfer is needed only for the actual ordered
collection of shifts. We supply its normalized contraction above and
derive the read on every cycle from the chosen unary values on the raw
homogeneous basis. This is not a second transfer on each corner. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
open ContactDescent.Small ContactDescent.Small.SelectedCells
open ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open DiagonalTower DiagonalClasses DiagonalEnriched
open scoped Classical TensorProduct
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5700
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T)

structure UnitSDR where
  proj : ∀ i j n, (Ch S i j).X n →ₗ[k] S.space i j n
  inc : ∀ i j n, S.space i j n →ₗ[k] (Ch S i j).X n
  h : ∀ i j n, (Ch S i j).X (n+1) →ₗ[k] (Ch S i j).X n
  quotient : ∀ i j n (z : cycles (Ch S i j) n),
    proj i j n z.val = DiagonalClasses.cls (Ch S i j) n z
  unit : ∀ i, inc i i 0 (D.dg.ident (S.labels.obj i)) = D.dg.id (S.labels.obj i)
  pd : ∀ i j n x, proj i j (n+1) ((Ch S i j).d n x) = 0
  di : ∀ i j n x, (Ch S i j).d n (inc i j n x) = 0
  pi : ∀ i j n x, proj i j n (inc i j n x) = x
  deforms : ∀ i j n x, (Ch S i j).d n (h i j n x) +
    h i j (n+1) ((Ch S i j).d (n+1) x) = x - inc i j (n+1) (proj i j (n+1) x)
  ph : ∀ i j n x, proj i j n (h i j n x) = 0
  hi : ∀ i j n x, h i j n (inc i j (n+1) x) = 0
  hh : ∀ i j n x, h i j n (h i j (n+1) x) = 0

def contraction : UnitSDR S where
  proj := project S
  inc := lift S
  h := htpy S
  quotient := project_cycle S
  unit := lift_id S
  pd := project_d S
  di := lift_cycle S
  pi := project_lift S
  deforms := deformation S
  ph := project_htpy S
  hi := htpy_lift S
  hh := normalized S

/-- Strict transfer for this very dg quiver, in LH's own sign convention,
on genuine composable rows. The only unary input here is on raw basis
vectors with the canonical shift of degree; there is no all-word
coderivation axiom and no assumptions on the restricted arrows. -/
def ObjectLH : Prop :=
  ∀ C : UnitSDR S, ∃ (m : MixedRows S) (f : ProjectRows S),
    (∀ a i j (p : S.matrixIncidence.Path i j [a]) (ne), m [a] i j p ne = 0) ∧
    (∀ w, (∃ i, S.unitLabel i ∈ w) → w.length ≠ 2 →
      ∀ i j (p : S.matrixIncidence.Path i j w) (ne), m w i j p ne = 0) ∧
    (∀ ⦃i j w⦄, S.matrixIncidence.Path i j w → w ≠ [] →
      taylor (-(operation S m)) (insertionBar S.labels.degree (-(operation S m)) (word w)) = 0) ∧
    Composable.Rows (inc S) (g S) (-(raw S)) (-(operation S m)) (transferRows S f) ∧
    (∀ w, (∃ i, one S i ∈ w) → 2 ≤ w.length →
      ∀ i j (p : (inc S).Path i j w) (ne), f w i j p ne = 0) ∧
    ∀ i j n (a : IX S i j n),
      HEq (f [pos S i j n a] i j (.cons rfl rfl (.nil _)) (by simp))
        (C.proj i j n (B S i j n a))

def storeRow (i j : Slot.{0}) (n : ℤ) : S.space i j n →ₗ[k] Letters k S.labels.Label :=
  (Finsupp.lmapDomain k k (S.place i j n)).comp (S.basis i j n).repr.toLinearMap

theorem storeRow_val (i j : Slot.{0}) (n : ℤ) (x : S.space i j n) :
    storeRow S i j n x = S.row i j n x := (Finsupp.embDomain_eq_mapDomain _ _).symm

theorem row_transport (i j : Slot.{0}) {n m : ℤ} {x : S.space i j n} {y : S.space i j m}
    (h : n = m) (e : HEq x y) : S.row i j n x = S.row i j m y := by
  subst n
  rw [eq_of_heq e]

theorem obtains (lh : ObjectLH S) : Nonempty (Tagged S) := by
  obtain ⟨m,f,z,v,a,q,t,u⟩ := lh (contraction S)
  refine ⟨⟨m,f,z,v,?_,Composable.rows_neg_iff.mp q,t,?_⟩⟩
  · intro i j w p ne
    have b := a p ne
    rw [Composable.signed_taylor,Composable.signed_insert,LinearMap.neg_apply,LinearMap.neg_apply,map_neg,neg_neg] at b
    exact b
  intro i j n x
  have e : (unary (transferRows S f)).comp (linear S i j n) =
      (storeRow S i j n).comp ((contraction S).proj i j n) := by
    apply (B S i j n).ext
    intro b
    rw [LinearMap.comp_apply,LinearMap.comp_apply,linear_apply,encode_atom,
      unary_single,storeRow_val]
    have p : (inc S).Path i j [pos S i j n b] := .cons rfl rfl (.nil _)
    rw [transferRows,entries_on f p (by simp)]
    exact row_transport S i j (by simp [degree,g,pos]) (u i j n b)
  have h := LinearMap.congr_fun e x.val
  rw [LinearMap.comp_apply,LinearMap.comp_apply,linear_apply,storeRow_val,
    (contraction S).quotient] at h
  exact h

#print axioms contraction
#print axioms ObjectLH
#print axioms obtains
end HigherReconstruction.PointRecovery.Morita.ShiftRows.Native
end
