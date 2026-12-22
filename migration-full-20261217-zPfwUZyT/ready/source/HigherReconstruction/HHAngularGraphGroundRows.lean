import HigherReconstruction.HHAngularGraphSchedule
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold

/-! The purely cubic sector reuses the very same angle measure.
A ground-only, covered graph with ordered outgoing flags compiles
to a Template by its actual tangent volume form. In particular the
integrated weight of that Template is not an unrelated scalar. -/
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial.Graph.Angular

structure Ground (k : Type) [Field k] (m : ℕ) where
  b : ℕ
  higher : 1 ≤ b
  frame : Graph b m
  target : Slot b m → Fin m
  ground : ∀ e, frame.dst e = .inr (target e)
  covers : Function.Surjective target
  val : ∀ i, 3 ≤ frame.valence i
  ordering : ∀ i, Fin (frame.valence i) ≃ {e // frame.src e = i}
  orientation : List ℤ → k

namespace Ground
variable (G : Ground k m)

def source (i : Fin (G.b+1)) : Source :=
  ⟨G.frame.valence i,fun u => (G.target (G.ordering i u).val).val⟩

def diagram : Diagram k := ⟨List.ofFn G.source,G.orientation⟩

theorem valences : G.diagram.sources.map Source.n = List.ofFn G.frame.valence :=
  List.map_ofFn _ _

theorem length : G.diagram.sources.length = G.b+1 := List.length_ofFn

theorem arity : (G.diagram.sources.map Source.n).sum = 2*(G.b+1)+m-2 := by
  rw [G.valences,List.sum_ofFn,G.frame.total]

theorem slots_cover (j : Fin m) :
    ∃ i, ∃ t, (G.source i).slots t = j.val := by
  obtain ⟨e,he⟩ := G.covers j
  let i := G.frame.src e
  let v : {q // G.frame.src q = i} := ⟨e,rfl⟩
  refine ⟨i,(G.ordering i).symm v,?_⟩
  change (G.target (G.ordering i ((G.ordering i).symm v)).val).val = j.val
  rw [Equiv.apply_symm_apply]
  exact congrArg Fin.val he

theorem valid : Valid m G.diagram where
  active := List.length_pos_iff.mp (by rw [G.length];omega)
  cubic := by
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact G.val i
  target := by
    intro s hs t
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (G.target (G.ordering i t).val).isLt
  dimension := by rw [G.arity,G.length];omega
  hit := by
    intro j hj
    obtain ⟨i,t,h⟩ := G.slots_cover ⟨j,hj⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,t,h⟩

theorem distinct (i) : Function.Injective (G.source i).slots := by
  intro u v h
  have he : G.target (G.ordering i u).val = G.target (G.ordering i v).val := Fin.ext h
  apply (G.ordering i).injective
  apply Subtype.ext
  apply G.frame.simple
  change (G.frame.src _,G.frame.dst _) = (G.frame.src _,G.frame.dst _)
  rw [(G.ordering i u).property,(G.ordering i v).property,G.ground,G.ground,he]

abbrev size := (G.diagram.sources.map Source.n).sum

theorem axis_det (r : ℕ) :
    (Matrix.detRowAlternating : Alt K r r) (fun i => Pi.single i 1) = 1 := by
  change (Matrix.of (fun i : Fin r => Pi.single i (1:K)) : Matrix (Fin r) (Fin r) K).det = 1
  convert Matrix.det_one (n:=Fin r) (R:=K) using 2
  ext i j
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]


variable [LinearOrder K] (μ : Volumes K k)

def volume (x : OpenChart K G.b m) : Alt K G.size G.size :=
  (G.frame.rows x.val).det • Matrix.detRowAlternating

theorem basis_volume (x : OpenChart K G.b m) :
    G.volume x (fun i => Pi.single i 1) = (G.frame.rows x.val).det := by
  rw [volume,AlternatingMap.smul_apply,axis_det,smul_eq_mul,mul_one]

def numbering : Slot G.b m ≃ Fin G.size :=
  Fintype.equivFinOfCardEq (by rw [size,G.arity,dimension])

theorem full_frame (x : OpenChart K G.b m) (v : Matrix (Fin G.size) (Fin G.size) K) :
    G.volume x v =
      ((Matrix.reindex G.numbering G.numbering (G.frame.rows x.val)) * v.transpose).det := by
  rw [volume,AlternatingMap.smul_apply,smul_eq_mul,Matrix.det_mul,
    Matrix.det_reindex_self,Matrix.det_transpose]

def template : Template K k m where
  diagram := G.diagram
  valid := G.valid
  higher := by rw [G.length];have := G.higher;omega
  X := OpenChart K G.b m
  form := G.volume
  integrate := (μ G.b m).integrate
  empty := (μ G.b m).zero
  scalar := (μ G.b m).scalar

theorem angular :
    (G.template μ).scalar ((G.template μ).integrate (G.template μ).top) =
      (μ G.b m).weight G.frame := by
  exact congrArg (fun t => (μ G.b m).scalar ((μ G.b m).integrate t)) (funext G.basis_volume)

theorem integrated (v : List ℤ) :
    (G.template μ).integrated.coefficient v =
      (-1:k)^(G.b+1) * ((μ G.b m).weight G.frame * G.orientation v) := by
  rw [Template.integrated]
  dsimp only
  rw [G.angular]
  change (-1:k)^G.diagram.sources.length * _ = _
  rw [G.length]
  rfl

end Ground

#print axioms Ground.valid
#print axioms Ground.distinct
#print axioms Ground.full_frame
#print axioms Ground.angular
#print axioms Ground.integrated

end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
