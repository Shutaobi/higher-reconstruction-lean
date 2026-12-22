import HigherReconstruction.HHBarBareAlong
import HigherReconstruction.HHRebaseArrow
import HigherReconstruction.HHPrimitiveInverse

/-!
# §4: change from a bare dg target to minimal coordinates

Neither a splitting of the entire target nor a bar model for its letters
is required. Closed homogeneous elements have coordinates modulo boundaries;
the total unary map reflects boundaries by projection to each degree.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.Back
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {N : Model k I R} {D : Model k J S}
  {X Y Z : AlgebraDG k}


structure Presentation (X : AlgebraDG k) (D : Model k J S)
    (V : Words k J →ₗ[k] X.T) : Prop where
  t : Taylor D X.W X.d V
  n : ∀ b, D.m [b] = 0
  bij : ∀ q, Function.Bijective (classes t n q)

variable {V : Words k J →ₗ[k] X.T} (model : Presentation X D V)

include model in
theorem model_part [DirectSum.Decomposition X.W] (i : ℤ) (x : Letters k J) :
    V (letter (Word.weight k D.g i x)) = At.part X.W (i+1) (V (letter x)) := by
  have e : (V.comp letter).comp (Word.weight k D.g i) =
      (At.part X.W (i+1)).comp (V.comp letter) := by
    apply ext_letter
    intro a
    have hx : (V.comp letter) (Finsupp.single a 1) ∈ X.W (D.g a+1) := by
      simpa [LinearMap.comp_apply,letter_single,degree] using model.t.grade [a]
    change (V.comp letter) (Word.weight k D.g i (Finsupp.single a 1)) = At.part X.W (i+1) ((V.comp letter) (Finsupp.single a 1))
    rw [Word.weight_single]
    split
    · rename_i e
      rw [← e,At.part_hit _ hx]
    · rw [map_zero,At.part_miss _ hx (by omega)]
  exact LinearMap.congr_fun e x

include model in
theorem model_reflect (x : Letters k J) (y : X.T) (e : V (letter x) = X.d y) : x = 0 := by
  letI := X.valid.grading.chooseDecomposition
  ext j
  let i := D.g j
  let z : Top k D.g i := ⟨Word.weight k D.g i x,(Finsupp.mem_supported k _).mpr (by
    intro b hb
    change D.g b = i
    by_contra ne
    exact (Finsupp.mem_support_iff.mp hb) (by rw [Word.weight_val,if_neg ne]))⟩
  have h : z = 0 := by
    apply (model.bij i).injective
    rw [map_zero,classes,LinearMap.comp_apply,At.zero_iff]
    refine ⟨At.part X.W (i+1-1) y,At.part_mem _ _ _,?_⟩
    change X.d _ = V (letter (Word.weight k D.g i x))
    rw [model_part model,At.part_d _ _ (fun _ _ g => X.valid.shift g),e]
  have eq := congrArg (fun v : Top k D.g i => v.val j) h
  change Word.weight k D.g i x j = 0 at eq
  rw [Word.weight_val,if_pos rfl] at eq
  exact eq

include model in
theorem split_cycle {i : ℤ} {v : X.T} (gv : v ∈ X.W (i+1)) (dv : X.d v = 0) :
    ∃ (x : Letters k J) (y : X.T), (∀ j ∈ x.support,D.g j = i) ∧
      y ∈ X.W i ∧ V (letter x) + X.d y = v := by
  let z : At.cycles X.W X.d (i+1) := ⟨v,gv,dv⟩
  obtain ⟨x,e⟩ := (model.bij i).surjective ((At.boundaries X.W X.d (i+1)).mkQ z)
  have h : (At.boundaries X.W X.d (i+1)).mkQ (z - unaryLift model.t model.n i x) = 0 := by
    rw [map_sub,← e]
    exact sub_self _
  obtain ⟨y,g,hy⟩ := (At.zero_iff _).mp h
  rw [Int.add_sub_cancel] at g
  refine ⟨x.val,y,fun _ hj => out_weight x hj,g,?_⟩
  change X.d y = v - V (letter x.val) at hy
  rw [hy]; abel

#print axioms model_reflect
#print axioms split_cycle
end HigherReconstruction.HHPrimitive.COS.Back

