import HigherReconstruction.DiagonalBRTVBoundedHomUnit
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Defs

/-! The literal bounded coherent mapping cone of the same native degree-zero
arrow. The four homogeneous maps and signed commutators are computed on
its actual two components, before passing to any quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31

universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

private abbrev Term (A B : BoundedCoh R) (i : ℤ) :=
  B.cochain.X i × A.cochain.X (i+1)

private abbrev first (A B : BoundedCoh R) (i : ℤ) : Term A B i →ₗ[R] B.cochain.X i :=
  LinearMap.fst R _ _

private abbrev second (A B : BoundedCoh R) (i : ℤ) : Term A B i →ₗ[R] A.cochain.X (i+1) :=
  LinearMap.snd R _ _

private def fAt (f : Homogeneous A B 0) (i : ℤ) :
    A.cochain.X i →ₗ[R] B.cochain.X i :=
  f i

private theorem fAt_comm (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (i : ℤ) (x : A.cochain.X i) :
    B.cochain.d i (fAt f i x) = fAt f (i+1) (A.cochain.d i x) :=
  (delta_zero_iff f).mp hf i x

private theorem finiteProd (X Y : Type u) [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (hX : Module.Finite R X) (hY : Module.Finite R Y) :
    Module.Finite R (X × Y) := by
  obtain ⟨S, hSf, hSs⟩ := Submodule.fg_def.mp hX.1
  obtain ⟨T, hTf, hTs⟩ := Submodule.fg_def.mp hY.1
  refine ⟨Submodule.fg_def.mpr
    ⟨LinearMap.inl R X Y '' S ∪ LinearMap.inr R X Y '' T,
      (hSf.image (LinearMap.inl R X Y)).union (hTf.image (LinearMap.inr R X Y)), ?_⟩⟩
  rw [LinearMap.span_inl_union_inr, hSs, hTs, Submodule.prod_top]

/-- The differential is (d_B b+ f(a), -d_A a), with the A term shifted by one. -/
def cone (f : Homogeneous A B 0) (hf : delta 0 f = 0) : BoundedCoh R where
  cochain := {
    X := Term A B
    d := fun i => (((B.cochain.d i).comp (first A B i)) + (fAt f (i+1)).comp (second A B i)).prod
      (-((A.cochain.d (i+1)).comp (second A B i)))
    dd := by
      intro i w
      apply Prod.ext
      · change B.cochain.d (i+1) (B.cochain.d i w.1 + fAt f (i+1) w.2) +
          fAt f (i+1+1) (-A.cochain.d (i+1) w.2) = 0
        rw [map_add, B.cochain.dd, zero_add, map_neg, fAt_comm f hf (i+1) w.2,
          add_neg_cancel]
      · change -A.cochain.d (i+1+1) (-A.cochain.d (i+1) w.2) = 0
        rw [map_neg, A.cochain.dd, neg_zero, neg_zero] }
  finiteTerm i := finiteProd _ _ (B.finiteTerm i) (A.finiteTerm (i+1))
  lower := min B.lower (A.lower - 1)
  upper := max B.upper A.upper
  outside := by
    intro i h
    change i < min B.lower (A.lower - 1) ∨ max B.upper A.upper < i at h
    have hb : i < B.lower ∨ B.upper < i := by
      rcases h with h | h
      · exact Or.inl (lt_of_lt_of_le h (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (le_max_left _ _) h)
    have ha : i+1 < A.lower ∨ A.upper < i+1 := by
      rcases h with h | h
      · have hh := lt_of_lt_of_le h (min_le_right B.lower (A.lower-1))
        exact Or.inl (by omega)
      · have hh := lt_of_le_of_lt (le_max_right B.upper A.upper) h
        exact Or.inr (by omega)
    letI : Subsingleton (B.cochain.X i) := B.outside i hb
    letI : Subsingleton (A.cochain.X (i+1)) := A.outside (i+1) ha
    change Subsingleton (Term A B i)
    infer_instance

variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)

def targetIn : Homogeneous B (cone f hf) 0 := fun _ => LinearMap.id.prod 0

def targetOut : Homogeneous (cone f hf) B 0 := first A B

def sourceOut : Homogeneous (cone f hf) A 1 := second A B

private theorem prevAdd31 (i : ℤ) : i = target i (-1)+1 := by
  rw [target_eq]
  omega

def sourceIn : Homogeneous A (cone f hf) (-1) := fun i =>
  (0 : A.cochain.X i →ₗ[R] B.cochain.X (target i (-1))).prod
    (castComponent A (prevAdd31 i))

theorem targetIn_closed : delta 0 (targetIn f hf) = 0 := by
  apply (delta_zero_iff _).mpr
  intro i b
  change (B.cochain.d i b + fAt f (i+1) 0, -A.cochain.d (i+1) 0) =
    (B.cochain.d i b, 0)
  simp only [map_zero, add_zero, neg_zero]

theorem targetOut_targetIn : compose (targetOut f hf) (targetIn f hf) = idHom B := by
  funext i
  apply LinearMap.ext
  intro b
  rw [compose_zero]
  rfl

theorem sourceOut_targetIn : compose (sourceOut f hf) (targetIn f hf) = 0 := by
  funext i
  apply LinearMap.ext
  intro b
  rw [compose_eval]
  change castComponent A (compDegree i 0 1) (0 : A.cochain.X (i+1)) = 0
  exact map_zero _

theorem sourceOut_sourceIn : compose (sourceOut f hf) (sourceIn f hf) = idHom A := by
  funext i
  apply LinearMap.ext
  intro a
  rw [compose_eval]
  exact castComponent_trans A (prevAdd31 i) (compDegree i (-1) 1) a

theorem targetOut_delta : delta 0 (targetOut f hf) = -compose f (sourceOut f hf) := by
  funext i
  apply LinearMap.ext
  intro w
  rw [delta_zero_app]
  change B.cochain.d i w.1 - (B.cochain.d i w.1 + fAt f (i+1) w.2) =
    -fAt f (i+1) w.2
  abel

theorem sourceOut_closed : delta 1 (sourceOut f hf) = 0 := by
  funext i
  apply LinearMap.ext
  intro w
  rw [delta_eval]
  have hs : degreeSign R (1:ℤ) = -1 := by simp [degreeSign]
  rw [hs]
  change castComponent A (postDegree i 1) (A.cochain.d (i+1) w.2) -
    (-1 : R) • castComponent A (preDegree i 1) (-A.cochain.d (i+1) w.2) = 0
  rw [map_neg, neg_smul, one_smul, neg_neg]
  have ep : (show (i+1)+1 = target i (1+1) from postDegree i 1) =
      (show (i+1)+1 = target i (1+1) from preDegree i 1) := Subsingleton.elim _ _
  exact sub_eq_zero.mpr (congrArg
    (fun e : (i+1)+1 = target i (1+1) => castComponent A e (A.cochain.d (i+1) w.2)) ep)

private theorem cone_cast_pair {i j : ℤ} (e : i = j)
    (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    castComponent (cone f hf) e (b,a) =
      (castComponent B e b, castComponent A (congrArg (fun n : ℤ => n+1) e) a) := by
  cases e
  rfl

private theorem f_cast_back {i j : ℤ} (e : i = j) (a : A.cochain.X i) :
    castComponent B e.symm (fAt f j (castComponent A e a)) = fAt f i a := by
  cases e
  rfl

private theorem d_cast_back {i j : ℤ} (e : i = j) (a : A.cochain.X i) :
    castComponent A (congrArg (fun n : ℤ => n+1) e.symm)
      (A.cochain.d j (castComponent A e a)) = A.cochain.d i a := by
  cases e
  rfl

theorem sourceIn_delta : delta (-1) (sourceIn f hf) = compose (targetIn f hf) f := by
  funext i
  apply LinearMap.ext
  intro a
  rw [delta_eval]
  have hs : degreeSign R (-1:ℤ) = -1 := by simp [degreeSign]
  rw [hs]
  change castComponent (cone f hf) (postDegree i (-1))
      (B.cochain.d (target i (-1)) 0 + fAt f (target i (-1)+1) (castComponent A (prevAdd31 i) a),
        -A.cochain.d (target i (-1)+1) (castComponent A (prevAdd31 i) a)) -
    (-1 : R) • castComponent (cone f hf) (preDegree i (-1))
      (0, castComponent A (prevAdd31 (i+1)) (A.cochain.d i a)) = (fAt f i a, 0)
  rw [map_zero, zero_add, cone_cast_pair f hf, cone_cast_pair f hf]
  have hF : castComponent B (postDegree i (-1))
      (fAt f (target i (-1)+1) (castComponent A (prevAdd31 i) a)) = fAt f i a :=
    f_cast_back f (prevAdd31 i) a
  have hD : castComponent A (congrArg (fun n : ℤ => n+1) (postDegree i (-1)))
      (A.cochain.d (target i (-1)+1) (castComponent A (prevAdd31 i) a)) = A.cochain.d i a :=
    d_cast_back (prevAdd31 i) a
  have hP : castComponent A (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
      (castComponent A (prevAdd31 (i+1)) (A.cochain.d i a)) = A.cochain.d i a :=
    castComponent_trans A (prevAdd31 (i+1)) (congrArg (fun n : ℤ => n+1) (preDegree i (-1)))
      (A.cochain.d i a)
  rw [map_zero, map_neg, hF, hD, hP, neg_smul, one_smul, sub_neg_eq_add]
  exact Prod.ext (add_zero _) (neg_add_cancel _)

#print axioms cone
#print axioms targetIn_closed
#print axioms targetOut_targetIn
#print axioms sourceOut_targetIn
#print axioms sourceOut_sourceIn
#print axioms targetOut_delta
#print axioms sourceOut_closed
#print axioms sourceIn_delta
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
end
