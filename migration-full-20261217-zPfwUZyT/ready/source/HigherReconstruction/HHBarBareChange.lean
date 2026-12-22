import HigherReconstruction.HHBarBareApprox

/-!
# §4: exact linearization of both residuals

At the first open arity all proper products are determined by shorter
coefficients. A change (x,y) there adds −d x to the Maurer–Cartan error
and F x − d y to the gauge residual.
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

namespace Approx
variable {A₀ : Words k I →ₗ[k] Y.T} (m : N.d₁ = 0) (ta : Taylor N Y.W Y.d A₀)
  (F : Edge X Y) (a : Approx X Y N)

variable (b : Approx X Y N)

theorem below {n : ℕ} (e : ∀ v : List I, v.length < n → b.coord v = a.coord v) :
    Fil n (b.B - a.B) ∧ Fil n (b.K - a.K) := by
  constructor
  · intro w hw
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact congrArg Prod.fst (e _ hw)
  · intro w hw
    rw [LinearMap.sub_apply,sub_eq_zero]
    exact congrArg Prod.snd (e _ hw)

include m in
theorem flaw_change {w : List I}
    (e : ∀ v : List I, v.length < w.length → b.coord v = a.coord v) :
    flaw X N b.B (word w) =
      flaw X N a.B (word w) - X.d (b.B (word w) - a.B (word w)) := by
  have eb := (a.below b e).1
  have eu : (a.B.comp (parity N.g)) (word []) = 0 := by
    rw [LinearMap.comp_apply,parity_word,map_smul,a.u.nil,smul_zero]
  have ep : Fil w.length (b.B.comp (parity N.g) - a.B.comp (parity N.g)) := by
    rw [← LinearMap.sub_comp]
    exact fil_parity _ eb
  have q := conv_congr ep eb eu b.u.nil
  have r := eb.kill (b_smaller N m w)
  rw [LinearMap.sub_apply,sub_eq_zero] at r
  simp only [flaw,quadratic,LinearMap.sub_apply,q,LinearMap.comp_apply,r,map_sub]
  abel

include m ta in
theorem gap_change {w : List I}
    (e : ∀ v : List I, v.length < w.length → b.coord v = a.coord v) :
    b.gap F A₀ (word w) = a.gap F A₀ (word w) +
      F.f.alg (b.B (word w) - a.B (word w)) - Y.d (b.K (word w) - a.K (word w)) := by
  obtain ⟨eb,ek⟩ := a.below b e
  have ep : Fil w.length (b.pushed F - a.pushed F) := by
    intro v hv
    rw [pushed,pushed,← LinearMap.comp_sub,LinearMap.comp_apply,eb v hv,map_zero]
  have l := conv_congr ep ek (a.push_unit F).nil b.z
  have r := conv_top_left (fil_parity N.g ek) ta.empty
  rw [LinearMap.sub_comp,conv_sub₁,LinearMap.sub_apply,sub_eq_zero] at r
  have z := ek.kill (b_smaller N m w)
  rw [LinearMap.sub_apply,sub_eq_zero] at z
  simp only [gap,residual,LinearMap.sub_apply,LinearMap.add_apply,l,r]
  simp only [pushed,LinearMap.comp_apply,z,map_sub,AlgHom.toLinearMap_apply]
  abel

include m ta in
theorem simultaneous {w : List I} (e : ∀ v : List I, v.length < w.length → b.coord v = a.coord v)
    {x : X.T} {y : Y.T} (changeB : b.B (word w) = a.B (word w) + x)
    (changeK : b.K (word w) = a.K (word w) + y)
    (solve : X.d x = flaw X N a.B (word w) ∧ a.gap F A₀ (word w) + F.f.alg x = Y.d y) :
    flaw X N b.B (word w) = 0 ∧ b.gap F A₀ (word w) = 0 := by
  rw [a.flaw_change m b e,a.gap_change m ta F b e,changeB,changeK,
    add_sub_cancel_left,add_sub_cancel_left,solve.1,solve.2,sub_self,sub_self]
  exact ⟨rfl,rfl⟩

#print axioms simultaneous
end Approx
end HigherReconstruction.HHPrimitive.COS.Back

