import HigherReconstruction.DiagonalKellerNativeGraphEndpointMixedSupport21

/-! The right-to-left block is a genuine subcomplex of the same native
triangular graph Hochschild complex. Both sides of its inclusion and
projection are the literal products of the original homogeneous
tensor maps. The differential is the mixed block of the old d. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

def nativeGraphEndpointMixedProj21 (r : ℤ) :
    NativeHochTensorCochains31 (glue F) r →ₗ[k] NativeGraphMixedCoeffs21 F r where
  toFun R b a := R (.inr b) (.inl a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nativeGraphEndpointMixedIn21 (r : ℤ) :
    NativeGraphMixedCoeffs21 F r →ₗ[k] NativeHochTensorCochains31 (glue F) r := by
  let into : NativeGraphMixedCoeffs21 F r →ₗ[k]
      (NativeGraphLeftCoeffs21 F r × (NativeGraphRightCoeffs21 F r × NativeGraphMixedCoeffs21 F r)) :=
    { toFun := fun C => (0,(0,C))
      map_add' := by
        intro C C'
        apply Prod.ext
        · exact (zero_add (0 : NativeGraphLeftCoeffs21 F r)).symm
        · apply Prod.ext
          · exact (zero_add (0 : NativeGraphRightCoeffs21 F r)).symm
          · rfl
      map_smul' := by
        intro a C
        apply Prod.ext
        · exact (show a • (0 : NativeGraphLeftCoeffs21 F r) = 0 from smul_zero a).symm
        · apply Prod.ext
          · exact (show a • (0 : NativeGraphRightCoeffs21 F r) = 0 from smul_zero a).symm
          · rfl }
  exact (nativeGraphEndpointSplit21 F r).symm.toLinearMap.comp into

theorem nativeGraphEndpointMixed_left_inv21 (r : ℤ) :
    Function.LeftInverse (nativeGraphEndpointMixedProj21 F r) (nativeGraphEndpointMixedIn21 F r) := by
  intro C
  funext b a
  exact nativeGraphEndpointSplit_symm_mixed21 F 0 0 C b a

theorem nativeGraphEndpointMixed_project_ext21 {r : ℤ}
    (R : NativeHochTensorCochains31 (glue F) r)
    (hR : ∀ {x y : S ⊕ T}, graphNonMixedEndpoints21 x y →
      ∀ s : NativeHochShape31 (S ⊕ T) x y, R x y s = 0) :
    nativeGraphEndpointMixedIn21 F r (nativeGraphEndpointMixedProj21 F r R) = R := by
  funext x y s
  cases x with
  | inl a =>
    cases y with
    | inl a' => exact (hR (x:=.inl a) (y:=.inl a') trivial s).symm
    | inr b => exact (hR (x:=.inl a) (y:=.inr b) trivial s).symm
  | inr b =>
    cases y with
    | inl a => rfl
    | inr b' => exact (hR (x:=.inr b) (y:=.inr b') trivial s).symm

def nativeGraphEndpointMixedD21 (r : ℤ) :
    NativeGraphMixedCoeffs21 F r →ₗ[k] NativeGraphMixedCoeffs21 F (r+1) :=
  (nativeGraphEndpointMixedProj21 F (r+1)).comp
    (((nativeHochActualTensorCochain31 (glue F)).d r).comp (nativeGraphEndpointMixedIn21 F r))

theorem nativeGraphEndpointMixed_chain21 {r : ℤ} (C : NativeGraphMixedCoeffs21 F r) :
    nativeGraphEndpointMixedIn21 F (r+1) (nativeGraphEndpointMixedD21 F r C) =
      (nativeHochActualTensorCochain31 (glue F)).d r (nativeGraphEndpointMixedIn21 F r C) :=
  nativeGraphEndpointMixed_project_ext21 F _ (fun hxy s =>
    nativeGraphEndpointMixedExtension_d_zero21 F C hxy s)

def nativeGraphEndpointMixedCochain21 : Cochain.{u,max u v w t} k where
  X := NativeGraphMixedCoeffs21 F
  group r := inferInstanceAs (AddCommGroup (NativeGraphMixedCoeffs21 F r))
  module r := inferInstanceAs (Module k (NativeGraphMixedCoeffs21 F r))
  d := nativeGraphEndpointMixedD21 F
  dd r C := by
    apply (nativeGraphEndpointMixed_left_inv21 F ((r+1)+1)).injective
    rw [nativeGraphEndpointMixed_chain21,nativeGraphEndpointMixed_chain21,
      (nativeHochActualTensorCochain31 (glue F)).dd,map_zero]

#print axioms nativeGraphEndpointMixed_left_inv21
#print axioms nativeGraphEndpointMixed_project_ext21
#print axioms nativeGraphEndpointMixed_chain21
#print axioms nativeGraphEndpointMixedCochain21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
