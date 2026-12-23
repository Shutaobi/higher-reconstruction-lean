import HigherReconstruction.DiagonalWalkKellerOrdinaryInputs31

/-! Concrete change of interface for Keller 4.5--4.6. Work on the actual
normalized ordinary product. Source and target need not have the same
object universe. The cone has differential (y,x) ↦ (d y + P x,-d x). -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalClasses DiagonalEnriched
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} {F : L.Embedding M}

/-- Elementwise acyclicity of the cone of the published restriction, not
the rank or bijectivity of some comparison in a third Hochschild model. -/
theorem originalOrdinaryKellerConeGivesActualPullH25 (q : Total F)
    (exactCone :
      let D := nativeOrdinaryLowenTensorCochain31 M
      let E := nativeOrdinaryLowenTensorCochain31 L
      let P : ∀ j : ℤ, D.X j →ₗ[k] E.X j := fun j =>
        (nativeHochActualTensorPull31 q).app j
      ∀ (n : ℤ) (v : E.X (n+1)) (u : D.X (n+1+1)),
        E.d (n+1) v + P (n+1+1) u = 0 → D.d (n+1+1) u = 0 →
        ∃ (b : E.X n) (a : D.X (n+1)),
          E.d n b + P (n+1) a = v ∧ -(D.d (n+1) a) = u)
    (r : ℤ) : Function.Bijective (nativeOrdinaryLowenTensorPullH31 q r) := by
  let D := nativeOrdinaryLowenTensorCochain31 M
  let E := nativeOrdinaryLowenTensorCochain31 L
  let P : ∀ j : ℤ, D.X j →ₗ[k] E.X j := fun j =>
    (nativeHochActualTensorPull31 q).app j
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, r = n+1+1 := ⟨r-2,by omega⟩
  constructor
  · intro X Y e
    obtain ⟨x,rfl⟩ := (exacts D (n+1+1)).mkQ_surjective X
    obtain ⟨y,rfl⟩ := (exacts D (n+1+1)).mkQ_surjective Y
    have hb := (cls_eq (nativeOrdinaryLowenTensorPullCycles31 q (n+1+1) x)
      (nativeOrdinaryLowenTensorPullCycles31 q (n+1+1) y)).mp e
    change P _ x.val - P _ y.val ∈ boundaries E (n+1+1) at hb
    rw [← map_sub] at hb
    obtain ⟨b,hb⟩ := (boundary_at (D:=E) (n:=n+1) _).mp hb
    have hx : D.d (n+1+1) x.val = 0 := x.property
    have hy : D.d (n+1+1) y.val = 0 := y.property
    have hz : E.d (n+1) (-b) + P (n+1+1) (x.val-y.val) = 0 := by
      rw [map_neg,hb,neg_add_cancel]
    obtain ⟨_,a,_,ha⟩ := exactCone n (-b) (x.val-y.val) hz
      (show D.d (n+1+1) (x.val-y.val)=0 by rw [map_sub,hx,hy,sub_zero])
    apply (cls_eq x y).mpr
    apply (boundary_at (D:=D) (n:=n+1) _).mpr
    exact ⟨-a,by rw [map_neg]; exact ha⟩
  · intro Y
    obtain ⟨y,rfl⟩ := (exacts E (n+1+1)).mkQ_surjective Y
    have hy : E.d (n+1+1) y.val = 0 := y.property
    have hz : E.d (n+1+1) y.val + P (n+1+1+1) 0 = 0 := by rw [map_zero,hy,zero_add]
    obtain ⟨b,a,hb,ha⟩ := exactCone (n+1) y.val 0 hz (map_zero _)
    have ha' : D.d (n+1+1) a = 0 := neg_eq_zero.mp ha
    let x : cycles D (n+1+1) := ⟨a,ha'⟩
    refine ⟨cls D _ x,?_⟩
    rw [nativeOrdinaryLowenTensorPullH_cls31]
    symm
    apply (cls_eq y (nativeOrdinaryLowenTensorPullCycles31 q (n+1+1) x)).mpr
    apply (boundary_at (D:=E) (n:=n+1) _).mpr
    exact ⟨b,show E.d (n+1) b = y.val-P (n+1+1) a from eq_sub_of_add_eq hb⟩

#print axioms originalOrdinaryKellerConeGivesActualPullH25
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
