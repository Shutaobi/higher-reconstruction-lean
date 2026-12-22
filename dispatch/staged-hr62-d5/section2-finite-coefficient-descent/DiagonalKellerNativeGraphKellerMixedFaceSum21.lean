import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedUnaryFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerLiteralHomProduct21

/-! The actual ordered finite Hom-row sum: a supplied typed internal
face dictates a read of the literal product at that face's target,
not at an isomorphic replacement index. Its one-step degree witness
places the result in the requested output fiber. The concrete unary
part uses the original full A/P_F/B unary roster, not native d. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

private def nativeKellerFaceOutCast21 (Y : Cochain.{u,h} k) {i j : ℤ} (e : i=j) :
    Y.X i →ₗ[k] Y.X j := by
  cases e
  exact LinearMap.id

private theorem nativeKellerFaceOutCast_apply21 (Y : Cochain.{u,h} k) {i j : ℤ}
    (e : i=j) (x : Y.X i) :
    nativeKellerFaceOutCast21 Y e x = Eq.ndrec (motive:=Y.X) x e := by
  cases e
  rfl

def nativeKellerInteriorFaceHom21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁)
    (J : NativeKellerMixedInternalFace21 F I) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) I :=
  (nativeKellerFaceOutCast21 (M.hom b₀ (F.obj a₁)) (J.degree_match q)).comp
    ((C b₀ a₁ J.target).comp J.linear)

theorem nativeKellerInteriorFaceHom_read21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁)
    (J : NativeKellerMixedInternalFace21 F I) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerInteriorFaceHom21 F q I J C x =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ J.target (J.linear x)) (J.degree_match q) :=
  nativeKellerFaceOutCast_apply21 _ _ _

def nativeKellerInteriorFaceHomSum21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁)
    (J : List (NativeKellerMixedInternalFace21 F I)) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerCellHom21 F (q+1) I :=
  (J.map (fun f => nativeKellerInteriorFaceHom21 F q I f C)).sum

theorem nativeKellerInteriorFaceHomSum_read21 (q : ℤ) (I : NativeGraphKellerIndex21 b₀ a₁)
    (J : List (NativeKellerMixedInternalFace21 F I)) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerInteriorFaceHomSum21 F q I J C x =
      (J.map (fun f => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ f.target (f.linear x))
        (f.degree_match q))).sum := by
  induction J with
  | nil =>
    simp only [nativeKellerInteriorFaceHomSum21,List.map_nil,List.sum_nil,LinearMap.zero_apply]
  | cons f fs ih =>
    simp only [nativeKellerInteriorFaceHomSum21,List.map_cons,List.sum_cons,LinearMap.add_apply,
      nativeKellerInteriorFaceHom_read21]
    exact congrArg (fun z : (M.hom b₀ (F.obj a₁)).X (nativeGraphKellerCellOutDegree21 I (q+1)) =>
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ f.target (f.linear x)) (f.degree_match q) + z) ih

def nativeKellerMixedUnaryHomBoundary21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerLiteralHomProduct21 F (q+1) :=
  fun b a I => -twist q (nativeKellerInteriorFaceHomSum21 F q (b₀:=b) (a₁:=a) I
    (nativeKellerMixedUnaryFaces21 F I) C)

theorem nativeKellerMixedUnaryHomBoundary_read21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (I : NativeGraphKellerIndex21 b₀ a₁) (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerMixedUnaryHomBoundary21 F q C b₀ a₁ I x =
      -twist q (((nativeKellerMixedUnaryFaces21 F I).map
        (fun f => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ f.target (f.linear x))
          (f.degree_match q))).sum) := by
  by_cases e : q%2=0
  · simp only [nativeKellerMixedUnaryHomBoundary21,twist,if_pos e,LinearMap.neg_apply,
      nativeKellerInteriorFaceHomSum_read21]
  · simp only [nativeKellerMixedUnaryHomBoundary21,twist,if_neg e,LinearMap.neg_apply,
      nativeKellerInteriorFaceHomSum_read21]

#print axioms nativeKellerInteriorFaceHom_read21
#print axioms nativeKellerInteriorFaceHomSum_read21
#print axioms nativeKellerMixedUnaryHomBoundary_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
