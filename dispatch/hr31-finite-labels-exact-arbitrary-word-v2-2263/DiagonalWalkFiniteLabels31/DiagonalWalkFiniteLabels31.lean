import HigherReconstruction.DiagonalWalkRawRestriction31

/-! A tested Walk has finitely many labels and lifts exactly to their full
dg table, retaining every original letter. This localizes the matrix
argument word by word, without assuming the original Table is finite. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S}
variable {x y : S} {r : ℤ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000

def fullLabelIn31 (L : Table.{u,v,w} k S) (obj : T → S) : (L.full obj).Embedding L where
  obj := obj
  arrow := (L.full obj).identity

theorem fullLabelIn31_total (L : Table.{u,v,w} k S) (obj : T → S) :
    Total (fullLabelIn31 L obj) := by
  intro x y p
  exact Function.bijective_id

variable [DecidableEq S]

def labels31 (a : Walk L x y) : Finset S :=
  Walk.rec (motive:=fun _ _ => Finset S)
    ({x} : Finset S)
    (fun {_ z _} _ _ ih => insert z ih) a

theorem labels31_src (a : Walk L x y) : x ∈ labels31 a := by
  induction a with
  | nil => exact Finset.mem_singleton_self _
  | cons _ _ ih => exact Finset.mem_insert_of_mem ih

theorem labels31_dst (a : Walk L x y) : y ∈ labels31 a := by
  cases a with
  | nil => exact Finset.mem_singleton_self _
  | cons _ _ => exact Finset.mem_insert_self _ _

abbrev finiteObj31 (Q : Finset S) := {x : S // x ∈ Q}
abbrev finiteTable31 (L : Table.{u,v,w} k S) (Q : Finset S) :=
  L.full (fun x : finiteObj31 Q => x.val)

def liftFiniteWalk31 (Q : Finset S) (a : Walk L x y) (h : labels31 a ⊆ Q) :
    Walk (finiteTable31 L Q) ⟨x,h (labels31_src a)⟩ ⟨y,h (labels31_dst a)⟩ := by
  induction a with
  | nil => exact .nil _
  | cons f a ih =>
      have ha : labels31 a ⊆ Q := fun _ hj => h (Finset.mem_insert_of_mem hj)
      exact .cons f (ih ha)

theorem liftFiniteWalk31_map (Q : Finset S) (a : Walk L x y) (h : labels31 a ⊆ Q) :
    (liftFiniteWalk31 Q a h).map (fullLabelIn31 L (fun z : finiteObj31 Q => z.val)) = a := by
  induction a with
  | nil => rfl
  | cons f a ih =>
      let h' : labels31 a ⊆ Q := fun _ hj => h (Finset.mem_insert_of_mem hj)
      change Walk.cons f ((liftFiniteWalk31 Q a h').map (fullLabelIn31 L (fun z : finiteObj31 Q => z.val))) =
        Walk.cons f a
      exact congrArg (Walk.cons f) (ih h')

theorem rawDiff31_square_reduce_finite (f : RawTerms31 L r) (hf : Multilinear (rawCoeff31 f))
    (hFin : ∀ (Q : Finset S) (g : RawTerms31 (finiteTable31 L Q) r),
      Multilinear (rawCoeff31 g) →
        rawDiff31 (finiteTable31 L Q) (r+1) (rawDiff31 (finiteTable31 L Q) r g) = 0) :
    rawDiff31 L (r+1) (rawDiff31 L r f) = 0 := by
  funext x y a
  let Q := labels31 a
  let A := fullLabelIn31 L (fun z : finiteObj31 Q => z.val)
  have q : Total A := fullLabelIn31_total L _
  let z := liftFiniteWalk31 Q a (by intro j hj; exact hj)
  have hz : z.map A = a := liftFiniteWalk31_map Q a _
  let g := rawDiff31 L (r+1) (rawDiff31 L r f)
  have h := hFin Q (rawPull31 q r f) (rawPull31_multilinear q f hf)
  rw [rawPull31_diff,rawPull31_diff] at h
  have e : z.deg+(r+1+1)=a.deg+(r+1+1) := by rw [← deg_map A z,hz]
  have hzero : rawCoeff31 (rawPull31 q (r+1+1) g) z e = 0 := by
    change rawCoeffEval31 z e (rawPull31 q (r+1+1) g) = 0
    change rawPull31 q (r+1+1) g = 0 at h
    rw [h,map_zero]
  have hread := rawPull31_fits q g z e
  change A.push _ _ _ (rawCoeff31 (rawPull31 q (r+1+1) g) z e) = _ at hread
  rw [hzero,map_zero] at hread
  calc
    _ = rawCoeff31 g a rfl := rfl
    _ = rawCoeff31 g (z.map A) (by rw [hz]) := term_congr (rawCoeff31 g) hz.symm
    _ = 0 := hread.symm

#print axioms fullLabelIn31_total
#print axioms labels31_src
#print axioms labels31_dst
#print axioms liftFiniteWalk31_map
#print axioms rawDiff31_square_reduce_finite
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
