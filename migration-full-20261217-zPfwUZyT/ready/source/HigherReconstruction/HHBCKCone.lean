import HigherReconstruction.HHBCKQuasi

/-! The genuine cone of an arbitrary homogeneous dg right-module map.
Acyclicity of this cone is proved elementwise from the actual cohomology
bijection. No abstract triangle or resolution comparison is used. -/
noncomputable section
namespace HigherReconstruction.HHBarMap.LiteralK.Closed
open BarCoderivation BarDesuspension DGSide
universe u
variable {k A R Q : Type u} [Field k] [Ring R] [Algebra k R] [Ring Q] [Algebra k Q]
    {M : Model k A R} {P : DGSide M Q} {X Y : Obj P} (f : Closed X Y)

def prodAction (Y X : Obj P) : RightAct k Q (Y.V × X.V) where
  act := {
    toFun q := (Y.dg.action.act q).prodMap (X.dg.action.act q)
    map_add' q r := by
      apply LinearMap.ext
      intro z
      simp only [map_add,LinearMap.prodMap_apply,LinearMap.add_apply]
      rfl
    map_smul' a q := by
      apply LinearMap.ext
      intro z
      simp only [map_smul,LinearMap.prodMap_apply,LinearMap.smul_apply,RingHom.id_apply]
      rfl
  }
  one z := Prod.ext (Y.dg.action.one z.1) (X.dg.action.one z.2)
  mul q r z := Prod.ext (Y.dg.action.mul q r z.1) (X.dg.action.mul q r z.2)

def cone : Target P (Y.V × X.V) where
  action := prodAction Y X
  δ := ((Y.dg.δ.comp (LinearMap.fst k Y.V X.V)) + f.f.comp (LinearMap.snd k Y.V X.V)).prod
      (-(X.dg.δ.comp (LinearMap.snd k Y.V X.V)))
  weight i := (Y.dg.weight i).prod (X.dg.weight (i+1))
  square z := by
    change (Y.dg.δ (Y.dg.δ z.1 + f.f z.2) + f.f (-X.dg.δ z.2),
        -X.dg.δ (-X.dg.δ z.2)) = (0,0)
    simp [f.chain,Y.dg.square,X.dg.square]
  δ_grade i z hz := by
    refine ⟨Submodule.add_mem _ (Y.dg.δ_grade i z.1 hz.1) ?_,?_⟩
    · simpa only [add_zero] using f.graded.2 (i+1) z.2 hz.2
    · exact Submodule.neg_mem _ (X.dg.δ_grade (i+1) z.2 hz.2)
  act_grade i z hz a := by
    refine ⟨Y.dg.act_grade i z.1 hz.1 a,?_⟩
    rw [show i+(M.g a+1)+1=i+1+(M.g a+1) by omega]
    exact X.dg.act_grade (i+1) z.2 hz.2 a
  leibniz i z hz q := by
    apply Prod.ext
    · change Y.dg.δ (Y.dg.action.act q z.1) + f.f (X.dg.action.act q z.2) =
        Y.dg.action.act q (Y.dg.δ z.1 + f.f z.2) +
          koszulSign k i • Y.dg.action.act (P.dQ q) z.1
      rw [Y.dg.leibniz i _ hz.1,f.graded.1,map_add]
      abel
    · change -X.dg.δ (X.dg.action.act q z.2) =
        X.dg.action.act q (-X.dg.δ z.2) + koszulSign k i • X.dg.action.act (P.dQ q) z.2
      rw [X.dg.leibniz (i+1) _ hz.2,← neg_sign,neg_smul,map_neg]
      abel

theorem cone_grade (i : ℤ) (z : Y.V × X.V) :
    z ∈ f.cone.weight i ↔ z.1 ∈ Y.dg.weight i ∧ z.2 ∈ X.dg.weight (i+1) := Iff.rfl

theorem cone_d (z : Y.V × X.V) :
    f.cone.δ z = (Y.dg.δ z.1 + f.f z.2, -X.dg.δ z.2) := rfl

theorem cone_act (q : Q) (z : Y.V × X.V) :
    f.cone.action.act q z = (Y.dg.action.act q z.1,X.dg.action.act q z.2) := rfl

theorem reflect (q : quasi P (asClass f)) (i : ℤ) (x : X.V) (hx : x ∈ X.dg.weight (i+1))
    (dx : X.dg.δ x = 0) (y : Y.V) (hy : y ∈ Y.dg.weight i)
    (e : Y.dg.δ y + f.f x = 0) :
    ∃ u ∈ X.dg.weight i, X.dg.δ u = x := by
  let a : At.cycles X.dg.weight X.dg.δ (i+1) := ⟨x,hx,dx⟩
  have h : Function.Bijective (f.onH (i+1)) := q (i+1)
  have hz : (At.boundaries X.dg.weight X.dg.δ (i+1)).mkQ a = 0 := by
    apply h.injective
    rw [map_zero]
    change (At.boundaries Y.dg.weight Y.dg.δ (i+1)).mkQ (f.cycles (i+1) a) = 0
    apply (At.zero_iff _).mpr
    refine ⟨-y,by rw [add_sub_cancel_right]; exact Submodule.neg_mem _ hy,?_⟩
    change Y.dg.δ (-y) = f.f x
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_right e).symm
  obtain ⟨u,hu,eu⟩ := (At.zero_iff _).mp hz
  rw [add_sub_cancel_right] at hu
  exact ⟨u,hu,eu⟩

theorem lift_cycle (q : quasi P (asClass f)) (i : ℤ) (y : Y.V)
    (hy : y ∈ Y.dg.weight i) (dy : Y.dg.δ y = 0) :
    ∃ t ∈ X.dg.weight i, X.dg.δ t = 0 ∧ ∃ v ∈ Y.dg.weight (i-1), Y.dg.δ v = y - f.f t := by
  let a : At.cycles Y.dg.weight Y.dg.δ i := ⟨y,hy,dy⟩
  have h : Function.Bijective (f.onH i) := q i
  obtain ⟨t,ht⟩ := h.surjective ((At.boundaries Y.dg.weight Y.dg.δ i).mkQ a)
  obtain ⟨b,rfl⟩ := (At.boundaries X.dg.weight X.dg.δ i).mkQ_surjective t
  change (At.boundaries Y.dg.weight Y.dg.δ i).mkQ (f.cycles i b) =
    (At.boundaries Y.dg.weight Y.dg.δ i).mkQ a at ht
  have hzero : (At.boundaries Y.dg.weight Y.dg.δ i).mkQ (a - f.cycles i b) = 0 := by
    rw [map_sub,ht,sub_self]
  exact ⟨b.val,b.property.1,b.property.2,(At.zero_iff _).mp hzero⟩

theorem cone_acyclic (q : quasi P (asClass f)) : f.cone.Acyclic := by
  intro i z hz h
  obtain ⟨hy,hx⟩ := (f.cone_grade i z).mp hz
  rw [cone_d] at h
  obtain ⟨e,dx⟩ := Prod.mk.inj
    (show (Y.dg.δ z.1 + f.f z.2,-X.dg.δ z.2) = (0,0) from h)
  obtain ⟨u,hu,du⟩ := f.reflect q i z.2 hx (neg_eq_zero.mp dx) z.1 hy e
  have hg : f.f u ∈ Y.dg.weight i := by simpa only [add_zero] using f.graded.2 i u hu
  have hcycle : Y.dg.δ (z.1 + f.f u) = 0 := by rw [map_add,f.chain,du,e]
  obtain ⟨t,ht,dt,v,hv,dv⟩ :=
    f.lift_cycle q i (z.1 + f.f u) (Submodule.add_mem _ hy hg) hcycle
  refine ⟨(v,t-u),?_,?_⟩
  · rw [cone_grade,sub_add_cancel]
    exact ⟨hv,Submodule.sub_mem _ ht hu⟩
  · rw [cone_d]
    change (Y.dg.δ v + f.f (t-u), -X.dg.δ (t-u)) = z
    apply Prod.ext
    · change Y.dg.δ v + f.f (t-u) = z.1
      rw [dv,map_sub]
      abel
    · change -X.dg.δ (t-u) = z.2
      rw [map_sub,dt,du,zero_sub,neg_neg]

#print axioms cone
#print axioms reflect
#print axioms lift_cycle
#print axioms cone_acyclic
end HigherReconstruction.HHBarMap.LiteralK.Closed
end
