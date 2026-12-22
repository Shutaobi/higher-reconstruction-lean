import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedPureMergeFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamFaces21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedFaceSum21

/-! The internal face list in original scan order on one P_F.
At each A letter: unary, then the pure A merge or the last-A
seam. Then P_F unary, then its right seam if present. Finally at
each B letter: unary, then the next pure B merge if present.
This list does not include the two external module faces or output d. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

def nativeKellerOrderedInterleave21 {X : Type*} : List X → List X → List X
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => x::y::nativeKellerOrderedInterleave21 xs ys

theorem nativeKellerOrderedInterleave_length21 {X : Type*} (xs ys : List X) :
    (nativeKellerOrderedInterleave21 xs ys).length = xs.length+ys.length := by
  induction xs generalizing ys with
  | nil => simp [nativeKellerOrderedInterleave21]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nativeKellerOrderedInterleave21]
    | cons y ys =>
      simp only [nativeKellerOrderedInterleave21,List.length_cons,ih]
      omega

theorem nativeKellerOrderedInterleave_map_sum21 {X V : Type*} [AddCommMonoid V]
    (f : X → V) (xs ys : List X) :
    ((nativeKellerOrderedInterleave21 xs ys).map f).sum = (xs.map f).sum+(ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp [nativeKellerOrderedInterleave21]
  | cons x xs ih =>
    cases ys with
    | nil => simp [nativeKellerOrderedInterleave21]
    | cons y ys =>
      simp only [nativeKellerOrderedInterleave21,List.map_cons,List.sum_cons,ih]
      exact (congrArg (f x + ·) (add_left_comm (f y) (xs.map f).sum (ys.map f).sum)).trans
        (add_assoc (f x) (xs.map f).sum (f y+(ys.map f).sum)).symm

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

def nativeKellerMixedInternalFaces21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    List (NativeKellerMixedInternalFace21 F I) :=
  let AU := (nativeKellerBarSideUnaryFaces21 L I.aPrefix 0).map (nativeKellerMixedInternalFaceFromA21 F I)
  let AM := (nativeKellerBarSideMergeFaces21 L I.aPrefix 0).map (nativeKellerMixedInternalFaceFromA21 F I)
  let dB := nativeHochDeg31 I.aPrefix+I.middleDegree
  let BU := (nativeKellerBarSideUnaryFaces21 M I.bSuffix dB).map (nativeKellerMixedInternalFaceFromB21 F I)
  let BM := (nativeKellerBarSideMergeFaces21 M I.bSuffix dB).map (nativeKellerMixedInternalFaceFromB21 F I)
  nativeKellerOrderedInterleave21 AU (AM ++ nativeKellerMixedLeftSeamFaces21 F I) ++
    (nativeKellerMixedInternalFaceMiddleD21 F I ::
      (nativeKellerMixedRightSeamFaces21 F I ++ nativeKellerOrderedInterleave21 BU BM))

theorem nativeKellerMixedInternalFaces_count21 (I : NativeGraphKellerIndex21 b₀ a₁) :
    (nativeKellerMixedInternalFaces21 F I).length =
      2*(nativeHochLength31 I.aPrefix+nativeHochLength31 I.bSuffix)+1 := by
  simp only [nativeKellerMixedInternalFaces21,List.length_append,List.length_cons,List.length_map,
    nativeKellerOrderedInterleave_length21,nativeKellerBarSideUnaryFaces_count21,
    nativeKellerBarSideMergeFaces_count21,nativeKellerMixedLeftSeamFaces_count21,nativeKellerMixedRightSeamFaces_count21]
  split
  · split
    · omega
    · omega
  · split
    · omega
    · omega

def nativeKellerMixedInternalHomBoundary21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q) :
    NativeGraphKellerLiteralHomProduct21 F (q+1) :=
  fun b a I => -twist q (nativeKellerInteriorFaceHomSum21 F q (b₀:=b) (a₁:=a) I
    (nativeKellerMixedInternalFaces21 F I) C)

theorem nativeKellerMixedInternalHomBoundary_read21 (q : ℤ) (C : NativeGraphKellerLiteralHomProduct21 F q)
    (I : NativeGraphKellerIndex21 b₀ a₁) (x : NativeGraphKellerCellInput21 F I) :
    nativeKellerMixedInternalHomBoundary21 F q C b₀ a₁ I x =
      -twist q (((nativeKellerMixedInternalFaces21 F I).map
        (fun f => Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (C b₀ a₁ f.target (f.linear x))
          (f.degree_match q))).sum) := by
  by_cases e : q%2=0
  · simp only [nativeKellerMixedInternalHomBoundary21,twist,if_pos e,LinearMap.neg_apply,
      nativeKellerInteriorFaceHomSum_read21]
  · simp only [nativeKellerMixedInternalHomBoundary21,twist,if_neg e,LinearMap.neg_apply,
      nativeKellerInteriorFaceHomSum_read21]

#print axioms nativeKellerOrderedInterleave_length21
#print axioms nativeKellerOrderedInterleave_map_sum21
#print axioms nativeKellerMixedInternalFaces_count21
#print axioms nativeKellerMixedInternalHomBoundary_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
