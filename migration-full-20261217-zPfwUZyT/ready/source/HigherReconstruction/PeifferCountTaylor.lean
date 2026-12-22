import HigherReconstruction.PeifferCountNatural
import HigherReconstruction.PeifferCountBar
/-! # Wordwise Taylor maps into actual ordinary and odd point algebras.
Uncurved, not required to preserve a chosen unit on the nose. Suspended
convention of the unbounded unfolding: b₁ = +d, b₂(sx,sy)=(-1)^(|x|-1)s(xy).
This is independent of the -d convention of §4. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600
open BarTriangular BarVariation BarCoderivation
variable {A : Type z}

abbrev Rows (k I A : Type*) [Field k] := List A → Square.Flat k I
def weigh (F : Rows k I A) : Words k A →ₗ[k] Square.Flat k I :=
  Finsupp.linearCombination k fun i => F (FreeMonoid.toList i)

omit [Fintype I] in
theorem weigh_word (F : Rows k I A) (w : List A) : weigh F (word w) = F w :=
  (Finsupp.linearCombination_single (v := fun i : FreeMonoid A => F (FreeMonoid.toList i)) k 1
    (FreeMonoid.ofList w)).trans (one_smul _ _)

def quadratic (g : A → ℤ) (F : Rows k I A) (w : List A) : Square.Flat k I :=
  ((splits w).map fun q =>
    koszulSign k (degree g q.1) • Square.product (F q.1) (F q.2)).sum

structure Taylor (b : I → P k I) (e : Bool) (g : A → ℤ) (m : Ops k A) (F : Rows k I A) :
    Prop where
  empty : F [] = 0
  grade : ∀ w, Homogeneous e (degree g w + 1) (F w)
  chain : ∀ w, weigh F (insertionBar g m (word w)) =
    Square.diff b (F w) + quadratic g F w

variable {b : I → P k I} {e : Bool} {g : A → ℤ} {m : Ops k A} {F : Rows k I A}

theorem Taylor.closed (h : Taylor b e g m F) (hm : Minimal g m) (a : A) :
    Square.diff b (F [a]) = 0 := by
  have t := h.chain [a]
  have s : insertionSites [a] = [([],[a],[])] := rfl
  have p : splits [a] = [([],[a]),([a],[])] := rfl
  have qa (x : Square.Flat k I) : Square.product 0 x = 0 := by
    simp [Square.product]
  have qb (x : Square.Flat k I) : Square.product x 0 = 0 := by
    simp [Square.product]
  simp only [insertionBar_word,s,insertAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    hm.unary,map_zero,mul_zero,zero_mul,smul_zero,quadratic,p,h.empty,qa,qb,add_zero] at t
  exact t.symm

variable (ι : k →+* K)
def changeRows (F : Rows k I A) : Rows K I A := fun w => flat ι I (F w)

theorem weigh_change (F : Rows k I A) (x : Words k A) :
    flat ι I (weigh F x) = weigh (changeRows ι F) (wordChange ι A x) := by
  rw [wordChange_row]
  refine comb_change ι (flat ι I) (flat_smul ι) (weigh F) (weigh (changeRows ι F)) ?_ x
  intro i
  change flat ι I (weigh F (word (FreeMonoid.toList i))) =
    weigh (changeRows ι F) (word (FreeMonoid.toList i))
  rw [weigh_word,weigh_word]
  rfl

theorem quadratic_change (g : A → ℤ) (F : Rows k I A) (w : List A) :
    flat ι I (quadratic g F w) = quadratic g (changeRows ι F) w := by
  simp only [quadratic,map_list_sum,List.map_map,Function.comp_def,flat_smul,sign_change,
    flat_product,changeRows]

theorem chain_change (b : I → P k I) (g : A → ℤ) (m : Ops k A) (F : Rows k I A) (w : List A) :
    weigh (changeRows ι F) (insertionBar g (ops ι m) (word w)) =
      Square.diff (columns ι b) (changeRows ι F w) + quadratic g (changeRows ι F) w ↔
    weigh F (insertionBar g m (word w)) = Square.diff b (F w) + quadratic g F w := by
  refine Iff.trans ?_ (flat_inj ι (I := I)).eq_iff
  rw [weigh_change,insert_word,map_add,flat_diff,quadratic_change]
  rfl

theorem taylor_iff : Taylor (columns ι b) e g (ops ι m) (changeRows ι F) ↔ Taylor b e g m F := by
  constructor
  · intro h
    exact ⟨flat_inj ι (h.empty.trans (map_zero _).symm),fun w => (grade_iff ι _ _ _).mp
      (h.grade w),fun w => (chain_change ι _ _ _ _ w).mp (h.chain w)⟩
  · intro h
    exact ⟨by rw [changeRows,h.empty,map_zero],fun w => (grade_iff ι _ _ _).mpr
      (h.grade w),fun w => (chain_change ι _ _ _ _ w).mpr (h.chain w)⟩

theorem Cover.outputs [Countable A] (F : Rows k I A) :
    Cover (fun L : Subfield k => ∃ F₀, changeRows L.subtype F₀ = F) := by
  refine Cover.imp (Cover.all (P := fun w (L : Subfield k) =>
    ∃ y, flat L.subtype I y = F w) (fun _ => Cover.pair _)) ?_
  intro L h
  choose f hf using h
  exact ⟨f,funext hf⟩

#print axioms Taylor.closed
#print axioms taylor_iff
#print axioms Cover.outputs

end HigherReconstruction.ContactDescent.Small

