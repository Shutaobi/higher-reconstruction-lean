import HigherReconstruction.HHBarBareLimit

/-!
# §§4–5: actual A∞ comparison along a bare dg zigzag

The only inputs besides minimality are the two strictly unital Taylor
quasi-isomorphisms to the endpoints and the path of dg quasi-isomorphisms.
A backward edge is handled using a homogeneous cycle in its comparison
cone. Endpoint coordinates are solved by a simultaneous gauge lift.
The resulting single arrow respects the specified path in every degree.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHArityCone
  HigherReconstruction.BarBianchi HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.HHBarMap
open DGSide DGSide.Lift
open scoped TensorProduct
universe u
variable {k I J R S Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring Q] [Algebra k Q] {M : Model k I R} {N : Model k J S}
  {X Y Z : AlgebraDG k}


variable {V : Words k I →ₗ[k] X.T} {W : Words k J →ₗ[k] Y.T}

theorem pull_taylor (a : Rebase.Arrow M N) (tb : Taylor N Y.W Y.d W) :
    Taylor M Y.W Y.d (W.comp (expand a.f)) := by
  have u := unital_pull a.strict (Back.unital_of_taylor tb)
  refine ⟨u.nil,fun w => Back.weight_vec Y N.g W tb.grade
    (expand_word_grade a.f M.g N.g a.grade w),u.unit,u.higher,?_⟩
  have e := twist_defect Y.d a.grade W tb.chain
  rw [defect,a.commute,sub_self,LinearMap.comp_zero,sub_zero] at e
  rw [e]
  abel

theorem pull_classes (a : Rebase.Arrow M N) (tb : Taylor N Y.W Y.d W)
    (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
    (q : ℤ) (x : Top k M.g q) :
    classes (pull_taylor a tb) m q x = classes tb n q (topUnary q a.grade x) := by
  apply congrArg (At.boundaries Y.W Y.d (q+1)).mkQ
  apply Subtype.ext
  change (W.comp (expand a.f)) (letter x.val) = W (letter (unary a.f x.val))
  rw [LinearMap.comp_apply,HHPrimitive.expand_letter]

theorem compare_over {A₀ : Words k I →ₗ[k] Y.T}
    (ta : Taylor M Y.W Y.d A₀) (tb : Taylor N Y.W Y.d W)
    (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
    (ub : ∀ q, Function.Bijective (classes tb n q)) :
    ∃ a : Rebase.Arrow M N, a.f [] = 0 ∧
      (∃ K : Words k I →ₗ[k] Y.T, K (word []) = 0 ∧ Back.Weight Y M.g 0 K ∧
        Kills M.u K ∧ residual M Y.d A₀ (W.comp (expand a.f)) K = 0) ∧
      ∀ q (x : Top k M.g q), classes tb n q (topUnary q a.grade x) = classes ta m q x := by
  let model : Back.Presentation Y N W := ⟨tb,n,ub⟩
  obtain ⟨b,h⟩ := Back.Trial.construct (Cut.minUnary m) ta model
  let a : Rebase.Arrow M N := ⟨b.f,b.g,b.u,b.chain (Cut.minUnary m) ta model h⟩
  refine ⟨a,b.z,⟨b.H,b.zh,b.gh,b.kh,h⟩,?_⟩
  intro q x
  rw [← pull_classes a tb m n]
  exact Back.gauge_classes ta m (pull_taylor a tb) b.zh b.gh h q x

theorem compare_path (p : Zigzag X Y) (ta : Taylor M X.W X.d V) (tb : Taylor N Y.W Y.d W)
    (m : ∀ i, M.m [i] = 0) (n : ∀ j, N.m [j] = 0)
    (ua : ∀ q, Function.Bijective (classes ta m q))
    (ub : ∀ q, Function.Bijective (classes tb n q)) :
    ∃ a : Rebase.Arrow M N, a.f [] = 0 ∧ Function.Bijective (unary a.f) ∧
      ∀ q (x : Top k M.g q), classes tb n q (topUnary q a.grade x) =
        p.equiv (q+1) (classes ta m q x) := by
  obtain ⟨A₀,t0,h0⟩ := Back.along ta m p
  obtain ⟨a,z,_,hc⟩ := compare_over t0 tb m n ub
  have h (q : ℤ) (x : Top k M.g q) :
      classes tb n q (topUnary q a.grade x) = p.equiv (q+1) (classes ta m q x) :=
    (hc q x).trans (h0 q x)
  refine ⟨a,z,HHPrimitive.unary_bijective a.grade (fun q => ?_),h⟩
  have bj := (p.equiv (q+1)).bijective.comp (ua q)
  have e : ⇑(classes tb n q) ∘ ⇑(topUnary q a.grade) =
      ⇑(p.equiv (q+1)) ∘ ⇑(classes ta m q) := funext (h q)
  rw [← e] at bj
  constructor
  · intro x y eq
    exact bj.injective (congrArg (classes tb n q) eq)
  · intro y
    obtain ⟨x,s⟩ := bj.surjective (classes tb n q y)
    exact ⟨x,(ub q).injective s⟩

#print axioms pull_taylor
#print axioms compare_over
#print axioms compare_path
end HigherReconstruction.HHPrimitive.COS
