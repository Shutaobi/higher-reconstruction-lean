import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedRightSeamLeibnizValues21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedInternalFaces21

/-! The actual three incident paths at the first-B seam of the
original inside list: seam then P unary; P unary then seam;
and first B unary then seam. Only the middle degree is carried
from the two differently parenthesized targets to m+p+1.
The A and remaining B tensors and both literal cuts are fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedRightSeamMiddleFiberCast21 {c a₁ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) {s s' : ℤ} (e : s=s') :
    NativeGraphKellerCellInput21 F (⟨c,b₁,vA,s,vB⟩ : NativeGraphKellerIndex21 b₀ a₁) →ₗ[k]
      NativeGraphKellerCellInput21 F (⟨c,b₁,vA,s',vB⟩ : NativeGraphKellerIndex21 b₀ a₁) := by
  cases e
  exact LinearMap.id

private def rightSeamTriple_pack21 {c a₁ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (s : ℤ)
    (x : nativeHochTensor31 L vA) (y : nativeHochTensor31 M vB) :
    (M.hom b₁ (F.obj c)).X s →ₗ[k]
      NativeGraphKellerCellInput21 F (⟨c,b₁,vA,s,vB⟩ : NativeGraphKellerIndex21 b₀ a₁) :=
  let P := (M.hom b₁ (F.obj c)).X s
  let B := nativeHochTensor31 M vB
  (TensorProduct.mk k (nativeHochTensor31 L vA) (P ⊗[k] B) x).comp ((TensorProduct.mk k P B).flip y)

private theorem rightSeamTriple_castPack21 {c a₁ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) {s s' : ℤ}
    (e : s=s') (x : nativeHochTensor31 L vA) (y : nativeHochTensor31 M vB) (z : (M.hom b₁ (F.obj c)).X s) :
    nativeKellerMixedRightSeamMiddleFiberCast21 F vA vB e (rightSeamTriple_pack21 F vA vB s x y z) =
      rightSeamTriple_pack21 F vA vB s' x y (cast (congrArg (fun j : ℤ => (M.hom b₁ (F.obj c)).X j) e) z) := by
  cases e
  rfl

private theorem rightSeamTriple_castTwistProduct21 {c : S} {b₁ b₂ : T} {m p s : ℤ}
    (e : m+p=s) (d : ℤ) (z : (M.hom b₂ (F.obj c)).X m) (g : (M.hom b₁ b₂).X p) :
    cast (congrArg (fun j : ℤ => (M.hom b₁ (F.obj c)).X j) e)
      (twist d (M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+p=m+p) z g)) =
      twist d (M.m (a:=b₁) (b:=b₂) (c:=F.obj c) e z g) := by
  cases e
  rfl

private theorem rightSeamTriple_castNegProduct21 {c : S} {b₁ b₂ : T} {m p s : ℤ}
    (e : m+p=s) (z : (M.hom b₂ (F.obj c)).X m) (g : (M.hom b₁ b₂).X p) :
    cast (congrArg (fun j : ℤ => (M.hom b₁ (F.obj c)).X j) e)
      (-(M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+p=m+p) z g)) =
      -(M.m (a:=b₁) (b:=b₂) (c:=F.obj c) e z g) := by
  cases e
  rfl

private theorem rightSeamTriple_twistOver21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d s : ℤ) (f : X →ₗ[k] Y) (x : X) :
    twist d (f (twist d (twist s x)))=twist s (f x) := by
  have h : twist d (f (twist d (twist s x)))=f (twist s x) := by
    by_cases hd : d%2=0
    · simp only [twist,if_pos hd]
    · simp only [twist,if_neg hd,map_neg,neg_neg]
  exact h.trans (twist_map f s x)

private theorem rightSeamTriple_twistWithin21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d s : ℤ) (f : X →ₗ[k] Y) (x : X) :
    twist d (twist s (f (twist d x)))=twist s (f x) := by
  have h : twist s (twist d x)=twist d (twist s x) :=
    (DiagonalRight.twist_sum s d x).symm.trans
      ((congrArg (fun i : ℤ => twist i x) (add_comm s d)).trans (DiagonalRight.twist_sum d s x))
  calc
    _ = twist d (f (twist s (twist d x))) := congrArg (twist d) (twist_map f s (twist d x)).symm
    _ = twist d (f (twist d (twist s x))) := congrArg (fun y => twist d (f y)) h
    _ = _ := rightSeamTriple_twistOver21 d s f x

private theorem rightSeamTriple_twistNegative21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d s : ℤ) (f : X →ₗ[k] Y) (x : X) :
    twist d (twist s (f (-(twist (d+s) x))))= -(f x) := by
  calc
    _ = twist (d+s) (f (-(twist (d+s) x))) := (DiagonalRight.twist_sum d s _).symm
    _ = _ := by
      by_cases ht : (d+s)%2=0
      · simp only [twist,if_pos ht,map_neg]
      · simp only [twist,if_neg ht,neg_neg]

private theorem rightSeamTriple_headUnaryPure21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (m p : ℤ)
    (x : nativeHochTensor31 L vA) (z : (M.hom b₂ (F.obj c)).X m)
    (g : (M.hom b₁ b₂).X p) (y : nativeHochTensor31 M vB) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let H := nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 vA+m) p
    let W := nativeKellerMixedInternalFaceFromB21 F I H
    let dg := (M.hom b₁ b₂).d p g
    W.linear (x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y))) =
      x ⊗ₜ[k] (z ⊗ₜ[k] ((-(twist (nativeHochDeg31 vA+m) dg)) ⊗ₜ[k] y)) := by
  intro I H W dg
  let A := nativeHochTensor31 L vA
  let B := nativeHochTensor31 M vB
  let P := (M.hom b₂ (F.obj c)).X m
  let hA : A →ₗ[k] A := LinearMap.id
  let hP : P →ₗ[k] P := LinearMap.id
  have hH : H.linear (g ⊗ₜ[k] y)=(-(twist (nativeHochDeg31 vA+m) dg)) ⊗ₜ[k] y := by
    change (TensorProduct.map (nativeKellerBarSideSlotD21 M (a:=b₁) (b:=b₂) (nativeHochDeg31 vA+m) p)
      (LinearMap.id : B →ₗ[k] B)) (g ⊗ₜ[k] y)=_
    simp only [TensorProduct.map_tmul,LinearMap.id_apply,nativeKellerBarSideSlotD_apply21]
    rfl
  have hW : W.linear (x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y)))=x ⊗ₜ[k] (z ⊗ₜ[k] (H.linear (g ⊗ₜ[k] y))) :=
    (TensorProduct.map_tmul hA (TensorProduct.map hP H.linear) x (z ⊗ₜ[k] (g ⊗ₜ[k] y))).trans
      (congrArg (fun q => x ⊗ₜ[k] q) (TensorProduct.map_tmul hP H.linear z (g ⊗ₜ[k] y)))
  exact hW.trans (congrArg (fun q => x ⊗ₜ[k] (z ⊗ₜ[k] q)) hH)

private theorem rightSeamTriple_ext21 {A P B C V : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup P] [Module k P]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup V] [Module k V]
    (f : A ⊗[k] (P ⊗[k] (B ⊗[k] C)) →ₗ[k] V)
    (h : ∀ x z g y, f (x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y)))=0) : f=0 := by
  apply TensorProduct.ext'
  intro x q
  let xAt := TensorProduct.mk k A (P ⊗[k] (B ⊗[k] C)) x
  have hx : f.comp xAt=0 := by
    apply TensorProduct.ext'
    intro z t
    let zAt := TensorProduct.mk k P (B ⊗[k] C) z
    have hz : (f.comp xAt).comp zAt=0 := by
      apply TensorProduct.ext'
      intro g y
      exact h x z g y
    exact LinearMap.congr_fun hz t
  exact LinearMap.congr_fun hx q

theorem nativeKellerMixedInternalRightSeamLeibniz_cross21 {c a₁ : S} {b₀ b₁ b₂ : T}
    (vA : NativeHochShape31 S c a₁) (vB : NativeHochShape31 T b₀ b₁) (m p : ℤ) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,vA,m,.cons (z:=b₂) p vB⟩
    let U := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m p
    let V := nativeKellerMixedInternalFaceMiddleD21 F I
    let W := nativeKellerMixedInternalFaceFromB21 F I
      (nativeKellerBarSideUnaryHead21 M (z:=b₂) vB (nativeHochDeg31 vA+m) p)
    let UP := nativeKellerMixedInternalFaceMiddleD21 F U.target
    let VU := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB (m+1) p
    let WU := nativeKellerMixedRightSeamFace21 F (b₂:=b₂) vA vB m (p+1)
    let eP : (m+1)+p=(m+p)+1 := by omega
    let eB : m+(p+1)=(m+p)+1 := (add_assoc m p 1).symm
    let TP := nativeKellerMixedRightSeamMiddleFiberCast21 F vA vB eP
    let TB := nativeKellerMixedRightSeamMiddleFiberCast21 F vA vB eB
    let J : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₁,vA,(m+p)+1,vB⟩
    let SP : NativeGraphKellerCellInput21 F U.target →ₗ[k] NativeGraphKellerCellInput21 F J := UP.linear
    SP.comp U.linear+(TP.comp VU.linear).comp V.linear+(TB.comp WU.linear).comp W.linear=0 := by
  intro I U V W UP VU WU eP eB TP TB J SP
  apply rightSeamTriple_ext21
  intro x z g y
  let d := nativeHochDeg31 vA
  let q : NativeGraphKellerCellInput21 F I := x ⊗ₜ[k] (z ⊗ₜ[k] (g ⊗ₜ[k] y))
  let dz := (M.hom b₂ (F.obj c)).d m z
  let dg := (M.hom b₁ b₂).d p g
  let μ := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+p=m+p) z g
  let δ := (M.hom b₁ (F.obj c)).d (m+p)
  let μP := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) eP dz g
  let μB := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) eB z dg
  let P₀ := (M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : (m+1)+p=(m+1)+p)).flip g
  let B₀ := M.m (a:=b₁) (b:=b₂) (c:=F.obj c) (rfl : m+(p+1)=m+(p+1)) z
  let pack := rightSeamTriple_pack21 F vA vB ((m+p)+1) x y
  let packP := rightSeamTriple_pack21 F vA vB ((m+1)+p) x y
  let packB := rightSeamTriple_pack21 F vA vB (m+(p+1)) x y
  have hU : U.linear q=x ⊗ₜ[k] (twist d (twist m μ) ⊗ₜ[k] y) :=
    nativeKellerMixedRightTensorAction_tmul21 F vA vB x z g y
  have hUP : SP (U.linear q)=pack (twist m (δ μ)) :=
    ((congrArg SP hU).trans
      (nativeKellerMixedMiddleTensorD_pure21 F vA vB x (twist d (twist m μ)) y)).trans
      (congrArg pack (rightSeamTriple_twistOver21 d m δ μ))
  have hV : V.linear q=x ⊗ₜ[k] (twist d dz ⊗ₜ[k] (g ⊗ₜ[k] y)) :=
    nativeKellerMixedMiddleTensorD_pure21 F vA (.cons (z:=b₂) p vB) x z (g ⊗ₜ[k] y)
  have hVU : VU.linear (V.linear q)=packP (twist (m+1) (P₀ dz)) :=
    ((congrArg VU.linear hV).trans
      (nativeKellerMixedRightTensorAction_tmul21 F vA vB x (twist d dz) g y)).trans
      (congrArg packP (rightSeamTriple_twistWithin21 d (m+1) P₀ dz))
  have hVP : TP (VU.linear (V.linear q))=pack (twist (m+1) μP) :=
    (congrArg TP hVU).trans ((rightSeamTriple_castPack21 F vA vB eP x y (twist (m+1) (P₀ dz))).trans
      (congrArg pack (rightSeamTriple_castTwistProduct21 F eP (m+1) dz g)))
  have hW : W.linear q=x ⊗ₜ[k] (z ⊗ₜ[k] ((-(twist (d+m) dg)) ⊗ₜ[k] y)) :=
    rightSeamTriple_headUnaryPure21 F vA vB m p x z g y
  have hWU : WU.linear (W.linear q)=packB (-(B₀ dg)) :=
    ((congrArg WU.linear hW).trans
      (nativeKellerMixedRightTensorAction_tmul21 F vA vB x z (-(twist (d+m) dg)) y)).trans
      (congrArg packB (rightSeamTriple_twistNegative21 d m B₀ dg))
  have hWB : TB (WU.linear (W.linear q))=pack (-μB) :=
    (congrArg TB hWU).trans ((rightSeamTriple_castPack21 F vA vB eB x y (-(B₀ dg))).trans
      (congrArg pack (rightSeamTriple_castNegProduct21 F eB z dg)))
  have hLeibniz : twist m (δ μ)+twist (m+1) μP+ -μB=0 :=
    nativeKellerMixedRightSeam_graphLeibnizValues21 F m p z g eP eB
  change SP (U.linear q)+TP (VU.linear (V.linear q))+TB (WU.linear (W.linear q))=0
  calc
    _ = (pack (twist m (δ μ))+pack (twist (m+1) μP))+pack (-μB) :=
      congrArg₂ (fun q t => q+t) (congrArg₂ (fun q t => q+t) hUP hVP) hWB
    _ = pack (twist m (δ μ)+twist (m+1) μP+ -μB) :=
      (congrArg (fun q => q+pack (-μB)) (map_add pack _ _).symm).trans (map_add pack _ _).symm
    _ = _ := (congrArg pack hLeibniz).trans (map_zero pack)

#print axioms nativeKellerMixedInternalRightSeamLeibniz_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
