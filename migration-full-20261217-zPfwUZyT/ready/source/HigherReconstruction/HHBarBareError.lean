import HigherReconstruction.HHBarBareUnit

/-!
# §4: lifting along a backwards quasi-isomorphism

An intermediate dg algebra need not have a chosen minimal model.
Lift a twisting cochain to it one input length at a time by solving
the elementary mapping-cone cycle equation. Injectivity and surjectivity
are used only via the actual homogeneous cohomology comparison.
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


private theorem reassoc (f g h : Words k I →ₗ[k] Q) :
    conv (LinearMap.mul k Q) (conv (LinearMap.mul k Q) f g) h =
      conv (LinearMap.mul k Q) f (conv (LinearMap.mul k Q) g h) :=
  conv_assoc _ _ (LinearMap.mul k Q) _ (fun a b c => mul_assoc a b c) f g h

variable {B₀ : Words k I →ₗ[k] X.T}

theorem weight_flaw (gb : Weight X N.g 1 B₀) : Weight X N.g 2 (flaw X N B₀) := by
  intro w
  have a := weight_combine X N.g _ _ (weight_parity X N.g _ gb) gb w
  have b := X.valid.shift (gb w)
  have c := weight_vec X N.g _ gb (b_grade N w)
  rw [flaw,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  rw [show degree N.g w+2 = degree N.g w+1+1 by omega]
  rw [add_assoc] at b c
  rw [add_assoc]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ a b) c

set_option maxHeartbeats 950000 in
theorem flaw_bianchi (gb : Weight X N.g 1 B₀) :
    X.d.comp (flaw X N B₀) - (flaw X N B₀).comp N.b =
      combine X B₀ (flaw X N B₀) -
      combine X ((flaw X N B₀).comp (parity N.g)) B₀ := by
  have pc : BarMarked.Coal (parity (k:=k) N.g) := parity_coal _
  have ss : N.b.comp N.b = 0 := N.square
  have d2 : X.d.comp (X.d.comp B₀) = 0 :=
    LinearMap.ext fun x => X.valid.square (B₀ x)
  have e := dg_odd X N.g (B₀.comp (parity N.g)) B₀ (weight_parity X N.g _ gb)
  unfold combine at *
  simp only [flaw,quadratic,LinearMap.comp_sub,LinearMap.sub_comp]
  rw [d2,e,conv_b,conv_pre _ _ _ pc]
  simp only [LinearMap.comp_assoc,ss,LinearMap.comp_zero,parity_b,parity_sq,
    LinearMap.comp_neg,LinearMap.comp_id,conv_neg₁,conv_sub₁,conv_sub₂,reassoc]
  abel

theorem flaw_cycle (m : N.d₁ = 0) (gb : Weight X N.g 1 B₀) (z : B₀ (word []) = 0)
    (w : List I) (v : Fil w.length (flaw X N B₀)) :
    X.d (flaw X N B₀ (word w)) = 0 := by
  have e := LinearMap.congr_fun (flaw_bianchi gb) (word w)
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,v.kill (b_smaller N m w),
    LinearMap.sub_apply,combine,combine,conv_top_right z v,
    conv_top_left (fil_parity N.g v) z,sub_zero,sub_zero] at e
  exact e

theorem push_flaw (F : Edge X Y) (N : Model k I R) (B₀ : Words k I →ₗ[k] X.T) :
    Y.d.comp (F.f.alg.toLinearMap.comp B₀) =
      quadratic N.g (F.f.alg.toLinearMap.comp B₀) - F.f.alg.toLinearMap.comp (flaw X N B₀) -
      (F.f.alg.toLinearMap.comp B₀).comp N.b := by
  rw [flaw,LinearMap.comp_sub,LinearMap.comp_sub,quadratic_map,← LinearMap.comp_assoc,
    F.f.linear_chain,LinearMap.comp_assoc,LinearMap.comp_assoc]
  abel

theorem cone_repair (F : Edge X Y) {i : ℤ} {r : X.T} {l : Y.T}
    (gr : r ∈ X.W (i+2)) (gl : l ∈ Y.W (i+1))
    (dr : X.d r = 0) (dl : Y.d l = - F.f.alg r) :
    ∃ (x : X.T) (y : Y.T), x ∈ X.W (i+1) ∧ y ∈ Y.W i ∧
      X.d x = r ∧ l + F.f.alg x = Y.d y := by
  have gl' : -l ∈ Y.W (i+2-1) := by
    rw [show i+2-1=i+1 by omega]
    exact Submodule.neg_mem _ gl
  obtain ⟨v,gv,dv⟩ := F.f.reflect_at F.qi gr dr gl' (by rw [map_neg,dl,neg_neg])
  rw [show i+2-1=i+1 by omega] at gv
  have e : Y.d (l+F.f.alg v) = 0 := by
    rw [map_add,dl,← F.f.chain,dv,neg_add_cancel]
  obtain ⟨x,hx,cx,y,hy,s⟩ := F.f.lift_at F.qi (Submodule.add_mem _ gl (F.f.grade gv)) e
  rw [Int.add_sub_cancel] at hy
  exact ⟨v-x,y,Submodule.sub_mem _ gv hx,hy,by rw [map_sub,dv,cx,sub_zero],
    by rw [map_sub,← add_sub_assoc,← s,add_sub_cancel_left]⟩

#print axioms flaw_bianchi
#print axioms flaw_cycle
#print axioms cone_repair
end HigherReconstruction.HHPrimitive.COS.Back

