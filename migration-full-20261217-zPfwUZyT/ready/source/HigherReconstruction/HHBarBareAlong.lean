import HigherReconstruction.HHBarBareConstruct

/-!
# §4: transport a strict unital Taylor map along any dg zigzag

We produce a genuine solution at every backward edge, not a chosen
comparison isomorphism on cohomology. The first Taylor term is the
transport on every homogeneous cycle class defined by the given path.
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


variable {A₀ B₀ K : Words k I →ₗ[k] X.T}
  (ta : Taylor N X.W X.d A₀) (m : ∀ i, N.m [i] = 0)

theorem unital_of_taylor (t : Taylor N X.W X.d B₀) : Unital N.u B₀ :=
  ⟨t.empty,t.unit,t.strict⟩

theorem residual_first (m : N.d₁ = 0) (za : A₀ (word []) = 0) (zk : K (word []) = 0)
    (zb : B₀ (word []) = 0)
    (e : residual N X.d A₀ B₀ K = 0) (x : Letters k I) :
    X.d (K (letter x)) = B₀ (letter x) - A₀ (letter x) := by
  have eq : X.d.comp (K.comp letter) = (B₀.comp letter) - (A₀.comp letter) := by
    apply ext_letter
    intro i
    have v : Fil ([i] : List I).length K := Lift.Candidate.fil_one zk
    have l := conv_top_right zb v
    have r := conv_top_left (fil_parity N.g v) za
    have u := LinearMap.congr_fun e (word [i])
    rw [residual,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.sub_apply,l,r,LinearMap.comp_apply,LinearMap.comp_apply,
      v.kill (b_smaller N m [i]),add_zero,add_zero,sub_zero,LinearMap.zero_apply,sub_eq_zero] at u
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,letter_single,one_smul]
    exact u.symm
  exact LinearMap.congr_fun eq x

theorem gauge_classes (tb : Taylor N X.W X.d B₀)
    (zk : K (word []) = 0) (gk : Weight X N.g 0 K)
    (e : residual N X.d A₀ B₀ K = 0) (q : ℤ) (x : Top k N.g q) :
    classes tb m q x = classes ta m q x := by
  rw [classes,classes,LinearMap.comp_apply,LinearMap.comp_apply,← sub_eq_zero,← map_sub,At.zero_iff]
  refine ⟨K (letter x.val),?_,residual_first (Cut.minUnary m) ta.empty zk tb.empty e x.val⟩
  have g := weight_vec X N.g _ gk (letter_grade (fun i hi => out_weight x hi))
  rw [add_zero] at g
  rw [Int.add_sub_cancel]
  exact g

theorem push (f : Edge X Y) (a : Taylor N X.W X.d A₀) :
    Taylor N Y.W Y.d (f.f.alg.toLinearMap.comp A₀) where
  empty := by rw [LinearMap.comp_apply,a.empty,map_zero]
  grade w := f.f.grade (a.grade w)
  unit := by rw [LinearMap.comp_apply,a.unit,AlgHom.toLinearMap_apply,map_one]
  strict w u l := by rw [LinearMap.comp_apply,a.strict w u l,map_zero]
  chain := by
    rw [LinearMap.comp_assoc,a.chain,LinearMap.comp_add,LinearMap.comp_neg,quadratic_map,
      ← LinearMap.comp_assoc,← f.f.linear_chain,LinearMap.comp_assoc]

theorem push_classes (f : Edge X Y) (q : ℤ) (x : Top k N.g q) :
    classes (push f ta) m q x = f.equiv (q+1) (classes ta m q x) := rfl

theorem lift_edge (f : Edge Y X) :
    ∃ (B : Words k I →ₗ[k] Y.T) (tb : Taylor N Y.W Y.d B),
      ∀ q (x : Top k N.g q), classes tb m q x = (f.equiv (q+1)).symm (classes ta m q x) := by
  obtain ⟨b,ob,e⟩ := Approx.construct (Cut.minUnary m) ta f
  have tb : Taylor N Y.W Y.d b.B := by
    refine ⟨b.u.nil,b.g,b.u.unit,b.u.higher,?_⟩
    rw [flaw,sub_eq_zero] at ob
    rw [← ob]; abel
  refine ⟨b.B,tb,?_⟩
  intro q x
  apply (f.equiv (q+1)).injective
  rw [LinearEquiv.apply_symm_apply,← push_classes]
  exact gauge_classes ta m (push f tb) b.z b.kg e q x

theorem along (p : Zigzag X Y) :
    ∃ (B : Words k I →ₗ[k] Y.T) (tb : Taylor N Y.W Y.d B),
      ∀ q (x : Top k N.g q), classes tb m q x = p.equiv (q+1) (classes ta m q x) := by
  induction p with
  | nil => exact ⟨A₀,ta,fun q x => by rw [Zigzag.equiv_nil];rfl⟩
  | fwd p f ih =>
    obtain ⟨B,tb,h⟩ := ih
    refine ⟨_,push f tb,?_⟩
    intro q x
    rw [push_classes tb m f,h,Zigzag.equiv_fwd,LinearEquiv.trans_apply]
  | bwd p f ih =>
    obtain ⟨B,tb,h⟩ := ih
    obtain ⟨C,tc,e⟩ := lift_edge tb m f
    refine ⟨C,tc,?_⟩
    intro q x
    rw [e,h,Zigzag.equiv_bwd,LinearEquiv.trans_apply]

#print axioms gauge_classes
#print axioms lift_edge
#print axioms along
end HigherReconstruction.HHPrimitive.COS.Back

