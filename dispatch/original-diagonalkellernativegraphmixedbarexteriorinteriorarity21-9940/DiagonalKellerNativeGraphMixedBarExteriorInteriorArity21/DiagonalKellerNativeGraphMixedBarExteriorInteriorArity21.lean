import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalFaces21
import HigherReconstruction.DiagonalKellerNativeHochBarSideFaceArity21

/-! Arity of the actual ordered internal differential. Each occurrence
in that list either retains the same A/B support length or removes one
literal slot. In particular an input of arity at least two cannot
reach the arity-zero augmentation through an internal face. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedBarInteriorArity21 {b : T} {a : S} (I : NativeGraphKellerIndex21 b a) : ℕ :=
  nativeHochLength31 I.aPrefix + nativeHochLength31 I.bSuffix

private theorem totalInterleave_mem21 {X : Type*} {x : X} {l r : List X}
    (h : x ∈ nativeKellerOrderedInterleave21 l r) : x ∈ l ∨ x ∈ r := by
  induction l generalizing r with
  | nil => exact Or.inr h
  | cons y l ih =>
    cases r with
    | nil => exact Or.inl h
    | cons z r =>
      change x ∈ y::z::nativeKellerOrderedInterleave21 l r at h
      rcases List.mem_cons.mp h with e | h
      · exact Or.inl (List.mem_cons.mpr (Or.inl e))
      rcases List.mem_cons.mp h with e | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl e))
      rcases ih h with hL | hR
      · exact Or.inl (List.mem_cons.mpr (Or.inr hL))
      · exact Or.inr (List.mem_cons.mpr (Or.inr hR))

private theorem totalLeftSeamFromView_arity21 {c a₁ : S} {b₀ d : T}
    (uA : NativeHochShape31 S c a₁) (uB : NativeHochShape31 T b₀ d) (m : ℤ)
    (view : NativeHochLastView21 c uA) :
    ∀ (f : NativeKellerMixedInternalFace21 F (⟨c,d,uA,m,uB⟩ : NativeGraphKellerIndex21 b₀ a₁)),
      f ∈ nativeKellerMixedLeftSeamFacesFromView21 F uA uB m view →
      nativeKellerMixedBarInteriorArity21 f.target+1=
        nativeKellerMixedBarInteriorArity21 (⟨c,d,uA,m,uB⟩ : NativeGraphKellerIndex21 b₀ a₁) := by
  cases view with
  | nil =>
    intro f h
    change f ∈ ([] : List _) at h
    simp at h
  | last v p =>
    intro f h
    change f ∈ [nativeKellerMixedLeftSeamFace21 F (a₀:=c) v uB p m] at h
    rw [List.mem_singleton] at h
    subst f
    change nativeHochLength31 v+nativeHochLength31 uB+1 =
      nativeHochLength31 (nativeHochShapeAppend31 v (.cons p (.nil c)))+nativeHochLength31 uB
    rw [nativeKellerBarLastAppend_length21]
    omega

private theorem totalLeftSeam_arity21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁)
    (f : NativeKellerMixedInternalFace21 F I) (h : f ∈ nativeKellerMixedLeftSeamFaces21 F I) :
    nativeKellerMixedBarInteriorArity21 f.target+1=nativeKellerMixedBarInteriorArity21 I := by
  rcases I with ⟨c,d,uA,m,uB⟩
  exact totalLeftSeamFromView_arity21 F uA uB m (nativeHochLastView21 uA) f h

private theorem totalRightSeam_arity21 {b₀ : T} {a₁ : S} (I : NativeGraphKellerIndex21 b₀ a₁)
    (f : NativeKellerMixedInternalFace21 F I) (h : f ∈ nativeKellerMixedRightSeamFaces21 F I) :
    nativeKellerMixedBarInteriorArity21 f.target+1=nativeKellerMixedBarInteriorArity21 I := by
  rcases I with ⟨c,d,uA,m,uB⟩
  cases uB with
  | nil =>
    change f ∈ ([] : List _) at h
    simp at h
  | @cons b₁ b₂ p uB =>
    change f ∈ [nativeKellerMixedRightSeamFace21 F uA uB m p] at h
    rw [List.mem_singleton] at h
    subst f
    change nativeHochLength31 uA+nativeHochLength31 uB+1 =
      nativeHochLength31 uA+(nativeHochLength31 uB+1)
    exact add_assoc _ _ _

theorem nativeKellerMixedInternalFaces_arity21 {b₀ : T} {a₁ : S}
    (I : NativeGraphKellerIndex21 b₀ a₁) (f : NativeKellerMixedInternalFace21 F I)
    (h : f ∈ nativeKellerMixedInternalFaces21 F I) :
    nativeKellerMixedBarInteriorArity21 I ≤ nativeKellerMixedBarInteriorArity21 f.target+1 := by
  dsimp only [nativeKellerMixedInternalFaces21] at h
  rcases List.mem_append.mp h with hA | hPB
  · rcases totalInterleave_mem21 hA with hAU | hAS
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hAU
      have hLen := nativeKellerBarSideUnaryFaces_arity21 L I.aPrefix 0 g hg
      change nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix ≤
        nativeHochLength31 g.target+nativeHochLength31 I.bSuffix+1
      omega
    · rcases List.mem_append.mp hAS with hAM | hSeam
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hAM
        have hLen := nativeKellerBarSideMergeFaces_arity21 L I.aPrefix 0 g hg
        change nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix ≤
          nativeHochLength31 g.target+nativeHochLength31 I.bSuffix+1
        omega
      · exact le_of_eq (totalLeftSeam_arity21 F I f hSeam).symm
  · rcases List.mem_cons.mp hPB with he | hB
    · subst f
      change nativeKellerMixedBarInteriorArity21 I ≤ nativeKellerMixedBarInteriorArity21 I+1
      omega
    · rcases List.mem_append.mp hB with hSeam | hBB
      · exact le_of_eq (totalRightSeam_arity21 F I f hSeam).symm
      · rcases totalInterleave_mem21 hBB with hBU | hBM
        · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hBU
          have hLen := nativeKellerBarSideUnaryFaces_arity21 M I.bSuffix
            (nativeHochDeg31 I.aPrefix+I.middleDegree) g hg
          change nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix ≤
            nativeHochLength31 I.aPrefix+nativeHochLength31 g.target+1
          omega
        · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hBM
          have hLen := nativeKellerBarSideMergeFaces_arity21 M I.bSuffix
            (nativeHochDeg31 I.aPrefix+I.middleDegree) g hg
          change nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix ≤
            nativeHochLength31 I.aPrefix+nativeHochLength31 g.target+1
          omega

#print axioms nativeKellerMixedBarInteriorArity21
#print axioms nativeKellerMixedInternalFaces_arity21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
