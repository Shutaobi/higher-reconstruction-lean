import HigherReconstruction.DiagonalBRTVBoundedNativeCone31

/-! The two missing underlying graded split-cone identities on the
actual bounded coherent cone, with the same four maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}
variable (f : Homogeneous A B 0) (hf : delta 0 f = 0)

theorem targetOut_sourceIn : compose (targetOut f hf) (sourceIn f hf) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  rw [compose_eval]
  change castComponent B (compDegree i (-1) 0) (0 : B.cochain.X (target i (-1))) = 0
  exact map_zero _

private theorem splitCastProd31 {i j : ℤ} (e : i = j)
    (b : B.cochain.X i) (a : A.cochain.X (i+1)) :
    castComponent (cone f hf) e (b,a) =
      (castComponent B e b, castComponent A (congrArg (fun p : ℤ => p+1) e) a) := by
  cases e
  rfl

private theorem targetIn_targetOut_app (i : ℤ) (x : (cone f hf).cochain.X i) :
    compose (targetIn f hf) (targetOut f hf) i x = (x.1,0) := by
  rw [compose_zero]
  rfl

private theorem sourceIn_sourceOut_app (i : ℤ) (x : (cone f hf).cochain.X i) :
    compose (sourceIn f hf) (sourceOut f hf) i x = (0,x.2) := by
  rw [compose_eval]
  let e : target (i+1) (-1) = i := compDegree i 1 (-1)
  have h : i+1 = target (i+1) (-1)+1 := by rw [target_eq]; omega
  change castComponent (cone f hf) e
      (0, castComponent A h x.2) = (0,x.2)
  rw [splitCastProd31 f hf, map_zero]
  apply Prod.ext
  · rfl
  · exact castComponent_trans A h (congrArg (fun p : ℤ => p+1) e) x.2

theorem targetIn_targetOut_add_sourceIn_sourceOut :
    (compose (targetIn f hf) (targetOut f hf) : Homogeneous (cone f hf) (cone f hf) 0) +
      (compose (sourceIn f hf) (sourceOut f hf) : Homogeneous (cone f hf) (cone f hf) 0) =
      idHom (cone f hf) := by
  funext i
  apply LinearMap.ext
  intro x
  change (compose (targetIn f hf) (targetOut f hf) : Homogeneous (cone f hf) (cone f hf) 0) i x +
    (compose (sourceIn f hf) (sourceOut f hf) : Homogeneous (cone f hf) (cone f hf) 0) i x = x
  rw [targetIn_targetOut_app f hf, sourceIn_sourceOut_app f hf]
  exact Prod.ext (add_zero _) (zero_add _)

#print axioms targetOut_sourceIn
#print axioms targetIn_targetOut_add_sourceIn_sourceOut
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeCone31
end
