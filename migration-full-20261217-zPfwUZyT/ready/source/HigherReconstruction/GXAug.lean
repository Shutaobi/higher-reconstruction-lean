import HigherReconstruction.GXOrder
import HigherReconstruction.GXChar
import HigherReconstruction.GXEpsilon

/-!
# The augmentation of the completed Jacobi algebra, compatible with H⁰Γ
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

def coefficient (k : Type u) [Field k] (w : List J) : Formal k J →ₗ[k] k :=
  (LinearMap.proj w).comp ((readList k J).comp (valid k J).subtype)

theorem constant_one (k J : Type u) [Field k] :
    coefficient k ([] : List J) (formal k J).one = 1 :=
  (unit_read (k:=k) ([]:List J)).trans (if_pos rfl)

theorem constant_mul (x y : Formal k J) :
    coefficient k [] ((formal k J).mul x y) = coefficient k [] x * coefficient k [] y :=
  convolution_value x.property y.property []

theorem linear_mul (x y : Formal k J) (a : J) :
    coefficient k [a] ((formal k J).mul x y) =
    coefficient k [] x * coefficient k [a] y + coefficient k [a] x * coefficient k [] y :=
  convolution_value x.property y.property [a]

variable {W : Series k J} (h : Normal (bouquet J) W)

include h in
theorem short_relation (w : List J) (hw : w.length < 2) :
    relations W ≤ LinearMap.ker (coefficient k w) :=
  fun x hx => (jac_minimal h (show x.val ∈ jac (order J) W from hx)).2 _ hw

def aug : (jacobi W).carrier.T →ₐ[k] k :=
  Bilin.character (relations_two W) (coefficient k []) (constant_one k J)
    constant_mul (short_relation h [] (by simp))

def linear (a : J) : (Formal k J ⧸ relations W) →ₗ[k] k :=
  (relations W).liftQ (coefficient k [a]) (short_relation h [a] (by simp))

theorem aug_mk (x : Formal k J) : aug h ((relations W).mkQ x) = coefficient k [] x := rfl

theorem linear_mk (a : J) (x : Formal k J) :
    linear h a ((relations W).mkQ x) = coefficient k [a] x := rfl

theorem product_linear (a : J) (x y : (jacobi W).carrier.T) :
    linear h a (x*y) = aug h x * linear h a y + linear h a x * aug h y := by
  obtain ⟨x,rfl⟩ := (relations W).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (relations W).mkQ_surjective y
  exact linear_mul x y a

theorem aug_h0 [Fintype J] (G : Gamma (bouquet J) W)
    (x : (Coh.algebra G.dg).carrier.T) : aug G.normal (h0 G x) = G.epsilon PUnit.unit x := by
  obtain ⟨x,rfl⟩ := (Coh.B G.dg).mkQ_surjective x
  change readList k J (series k J (raw G x.val)) [] = _
  rw [read_series]
  rfl

#print axioms aug
#print axioms product_linear
#print axioms aug_h0
end HigherReconstruction.PCDual.GZ.Jacobi
