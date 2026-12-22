import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalLeftSeamLeibnizSuccessor21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedLeftSeamLeibnizValues21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOldAPrefixLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorLeftSeam21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorGradedCellExt21

/-! The original left inside Leibniz triple (last A unary then
its actual left-seam successor; left seam then P unary; P unary
then left seam). The native last-A target is read through its
actual successor list, retaining both exterior grades and cuts. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem leftSeamTotal_dAfterSign21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d : ℤ) (f : X →ₗ[k] Y) (x : X) :
    twist d (f (twist d (-x)))= -(f x) := by
  by_cases hd : d%2=0
  · simp only [twist,if_pos hd,map_neg]
  · simp only [twist,if_neg hd,neg_neg]

private theorem leftSeamTotal_dBeforeSign21 {X Y : Type*}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (d p : ℤ) (f : X →ₗ[k] Y) (x : X) :
    twist d (-(f (twist (d+(p-1)) x)))=twist p (f x) := by
  let t := d+(d+(p-1))
  have hpar : t%2=(p-1)%2 := by dsimp [t]; omega
  have hE : twist t (f x)=twist (p-1) (f x) := by unfold twist; rw [hpar]
  have hp : twist p (f x)= -(twist (p-1) (f x)) :=
    (congrArg (fun j : ℤ => twist j (f x)) (show p=(p-1)+1 by omega)).trans (by rw [twist_succ])
  calc
    _ = -(twist d (f (twist (d+(p-1)) x))) := by unfold twist; split <;> rfl
    _ = -(twist d (twist (d+(p-1)) (f x))) := congrArg (fun w => -(twist d w)) (twist_map f _ x)
    _ = -(twist t (f x)) := congrArg Neg.neg (DiagonalRight.twist_sum d (d+(p-1)) (f x)).symm
    _ = -(twist (p-1) (f x)) := congrArg Neg.neg hE
    _ = _ := hp.symm

private theorem leftSeamTotal_seamThenMiddle21 {a₀ a₁ a₂ : S} {b₀ b₁ : T} {p m : ℤ}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (Y : nativeHochTensor31 M vB) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let A₀ := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let A := nativeHochPureTensor31 (L:=L) vA x
    let S := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
    let D := nativeKellerMixedInternalFaceMiddleD21 F S.target
    let μ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
      (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
    D.linear (S.linear (A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y))) =
      A ⊗ₜ[k] ((-((M.hom b₁ (F.obj a₁)).d (p+m) μ)) ⊗ₜ[k] Y) := by
  intro W A₀ A S D μ
  let d := nativeHochDeg31 vA
  let δ := (M.hom b₁ (F.obj a₁)).d (p+m)
  let pack := fun q : (M.hom b₁ (F.obj a₁)).X ((p+m)+1) => A ⊗ₜ[k] (q ⊗ₜ[k] Y)
  have hS : S.linear (A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y))=A ⊗ₜ[k] (twist d (-μ) ⊗ₜ[k] Y) :=
    nativeKellerMixedInternalLeftSeam_pure21 F vA vB x g z Y
  exact ((congrArg D.linear hS).trans
    (nativeKellerMixedMiddleTensorD_pure21 F vA vB A (twist d (-μ)) Y)).trans
      (congrArg pack (leftSeamTotal_dAfterSign21 d δ μ))

private theorem leftSeamTotal_middleThenSeam21 {a₀ a₁ a₂ : S} {b₀ b₁ : T} {p m : ℤ}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁)
    (x : nativeHochTuple31 L vA) (g : (L.hom a₀ a₁).X p)
    (z : (M.hom b₁ (F.obj a₀)).X m) (Y : nativeHochTensor31 M vB) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,W,m,vB⟩
    let A₀ := nativeHochPureTensor31 (L:=L) W
      (nativeHochTupleAppend31 vA (.cons (z:=a₁) p (.nil a₀)) x (g,PUnit.unit))
    let A := nativeHochPureTensor31 (L:=L) vA x
    let D := nativeKellerMixedInternalFaceMiddleD21 F I
    let S := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p (m+1)
    let μ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
      (rfl : p+(m+1)=p+(m+1)) (F.push a₀ a₁ p g) ((M.hom b₁ (F.obj a₀)).d m z)
    S.linear (D.linear (A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y)))=A ⊗ₜ[k] (twist p μ ⊗ₜ[k] Y) := by
  intro W I A₀ A D S μ
  let d := nativeHochDeg31 vA
  let dz := (M.hom b₁ (F.obj a₀)).d m z
  let mul := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁)
    (rfl : p+(m+1)=p+(m+1)) (F.push a₀ a₁ p g)
  let pack := fun q : (M.hom b₁ (F.obj a₁)).X (p+(m+1)) => A ⊗ₜ[k] (q ⊗ₜ[k] Y)
  have hD : D.linear (A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y))=A₀ ⊗ₜ[k] (twist (nativeHochDeg31 W) dz ⊗ₜ[k] Y) :=
    nativeKellerMixedMiddleTensorD_pure21 F W vB A₀ z Y
  have hPhase : nativeHochDeg31 W=d+(p-1) := by
    calc
      _ = nativeHochDeg31 vA+nativeHochDeg31 (.cons (z:=a₁) p (.nil a₀)) :=
        nativeHochShapeAppend_deg31 vA (.cons (z:=a₁) p (.nil a₀))
      _ = _ := by change d+(p-1+0)=_; rw [add_zero]
  have hc : twist d (-(mul (twist (nativeHochDeg31 W) dz)))=twist p μ :=
    (congrArg (fun s : ℤ => twist d (-(mul (twist s dz)))) hPhase).trans
      (leftSeamTotal_dBeforeSign21 d p mul dz)
  exact ((congrArg S.linear hD).trans
    (nativeKellerMixedInternalLeftSeam_pure21 F vA vB x g (twist (nativeHochDeg31 W) dz) Y)).trans
      (congrArg pack hc)

private def leftSeamTotal_pack21 {a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (N j r s : ℤ)
    (o : (L.hom a₂ a).X j) (A : nativeHochTensor31 L vA) (Y : nativeHochTensor31 M vB) (y : (M.hom b b₀).X r) :
    (M.hom b₁ (F.obj a₁)).X s →ₗ[k] NativeKellerMixedBarExteriorTotal21 F a b N :=
  let K : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₁,b₁,vA,s,vB⟩
  (nativeKellerMixedBarExteriorTotalRead21 F a b N K j r).comp
    (nativeKellerMixedBarExteriorMiddleAt21 F a b K j r o A Y y)

private theorem leftSeamTotal_readMulOfDegree21 {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (N j r : ℤ) {p m s : ℤ}
    (e : p+m=s) (o : (L.hom a₂ a).X j) (A : nativeHochTensor31 L vA)
    (Y : nativeHochTensor31 M vB) (y : (M.hom b b₀).X r)
    (g : (L.hom a₀ a₁).X p) (z : (M.hom b₁ (F.obj a₀)).X m) :
    leftSeamTotal_pack21 F a b vA vB N j r (p+m) o A Y y
        (M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p g) z) =
      leftSeamTotal_pack21 F a b vA vB N j r s o A Y y
        (M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) e (F.push a₀ a₁ p g) z) := by
  cases e
  rfl

theorem nativeKellerMixedBarExteriorTotalLeftSeamLeibniz_cross21 {n : ℤ}
    {a₀ a₁ a₂ : S} {b₀ b₁ : T}
    (vA : NativeHochShape31 S a₁ a₂) (vB : NativeHochShape31 T b₀ b₁) (j p m r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨a₀,b₁,nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀)),m,vB⟩ :
        NativeGraphKellerIndex21 b₀ a₂) j r=n) :
    let W := nativeHochShapeAppend31 vA (.cons (z:=a₁) p (.nil a₀))
    let I : NativeGraphKellerIndex21 b₀ a₂ := ⟨a₀,b₁,W,m,vB⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₂,I,j,r,e⟩
    let H := nativeKellerSideUnaryLast21 L vA a₀ p 0
    let U := nativeKellerMixedInternalFaceFromA21 F I H
    let S := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p m
    let D := nativeKellerMixedInternalFaceMiddleD21 F I
    let SD := nativeKellerMixedInternalFaceMiddleD21 F S.target
    let DS := nativeKellerMixedLeftSeamFace21 F (a₀:=a₀) vA vB p (m+1)
    let fU := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i U
    let fS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i S
    let fD := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i D
    let fSD := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fS.target SD
    let fDS := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fD.target DS
    let readNext := fun V : NativeKellerMixedInternalFace21 F U.target =>
      nativeKellerMixedBarExteriorTotalFaceRead21 F a b
        (nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fU.target V)
    let next := ((nativeKellerMixedLeftSeamFaces21 F U.target).map readNext).sum
    next.comp fU.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fSD).comp fS.linear+
      (nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDS).comp fD.linear=0 := by
  intro W I i H U S D SD DS fU fS fD fSD fDS readNext next
  let N := (n+1)+1
  let eA : (p+1)+m=(p+m)+1 := by omega
  let eP : p+(m+1)=(p+m)+1 := (add_assoc p m 1).symm
  apply nativeKellerMixedBarExteriorGradedCell_ext21 F a b i
  intro o atup z btup y w
  let last := NativeHochShape31.cons (z:=a₁) p (.nil a₀)
  obtain ⟨x,tl,ht⟩ := nativeKellerOriginalTupleAppend_exists21 L vA last atup
  rcases tl with ⟨g,seed⟩
  cases seed
  subst atup
  let A₀ := nativeHochPureTensor31 (L:=L) W
    (nativeHochTupleAppend31 vA last x (g,PUnit.unit))
  let A := nativeHochPureTensor31 (L:=L) vA x
  let Y := nativeHochPureTensor31 (L:=M) vB btup
  let q : NativeGraphKellerCellInput21 F I := A₀ ⊗ₜ[k] (z ⊗ₜ[k] Y)
  let dg := (L.hom a₀ a₁).d p g
  let dz := (M.hom b₁ (F.obj a₀)).d m z
  let μ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+m=p+m) (F.push a₀ a₁ p g) z
  let δ := (M.hom b₁ (F.obj a₁)).d (p+m)
  let μA := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) eA (F.push a₀ a₁ (p+1) dg) z
  let μP := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) eP (F.push a₀ a₁ p g) dz
  let μA₀ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : (p+1)+m=(p+1)+m) (F.push a₀ a₁ (p+1) dg) z
  let μP₀ := M.m (a:=b₁) (b:=F.obj a₀) (c:=F.obj a₁) (rfl : p+(m+1)=p+(m+1)) (F.push a₀ a₁ p g) dz
  let read := fun s : ℤ => leftSeamTotal_pack21 F a b vA vB N j r s o A Y y
  have hA : next (fU.linear w)=read ((p+m)+1) μA :=
    (nativeKellerMixedBarExteriorTotalLastAUnarySeam_successor21 F a b vA vB j p m r e o x g z Y y).trans
      (leftSeamTotal_readMulOfDegree21 F a b vA vB N j r eA o A Y y dg z)
  have hSD : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fSD (fS.linear w)=read ((p+m)+1) (-(δ μ)) :=
    (nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i S SD o q y).trans
      (congrArg (fun v => nativeKellerMixedBarExteriorTotalRead21 F a b N SD.target j r (o ⊗ₜ[k] (v ⊗ₜ[k] y)))
        (leftSeamTotal_seamThenMiddle21 F vA vB x g z Y))
  have hDS₀ : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDS (fD.linear w)=read (p+(m+1)) (twist p μP₀) :=
    (nativeKellerMixedBarExteriorTotalInsidePair_pureRead21 F a b n i D DS o q y).trans
      (congrArg (fun v => nativeKellerMixedBarExteriorTotalRead21 F a b N DS.target j r (o ⊗ₜ[k] (v ⊗ₜ[k] y)))
        (leftSeamTotal_middleThenSeam21 F vA vB x g z Y))
  have hCast : read (p+(m+1)) μP₀=read ((p+m)+1) μP :=
    leftSeamTotal_readMulOfDegree21 F a b vA vB N j r eP o A Y y g dz
  have hDS : nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDS (fD.linear w)=read ((p+m)+1) (twist p μP) :=
    hDS₀.trans ((twist_map (read (p+(m+1))) p μP₀).trans
      ((congrArg (twist p) hCast).trans (twist_map (read ((p+m)+1)) p μP).symm))
  have hRaw : -(δ μ)+twist p μP+μA=0 :=
    nativeKellerMixedLeftSeam_graphLeibnizValues21 F p m g z eP eA
  have hOrder : μA+(-(δ μ))+twist p μP=0 :=
    (add_assoc _ _ _).trans ((add_comm μA (-(δ μ)+twist p μP)).trans hRaw)
  let R := read ((p+m)+1)
  change next (fU.linear w)+nativeKellerMixedBarExteriorTotalFaceRead21 F a b fSD (fS.linear w)+
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b fDS (fD.linear w)=0
  calc
    _ = (R μA+R (-(δ μ)))+R (twist p μP) := congrArg₂ (fun t v => t+v) (congrArg₂ (fun t v => t+v) hA hSD) hDS
    _ = R (μA+(-(δ μ))+twist p μP) :=
      (congrArg (fun t => t+R (twist p μP)) (map_add R _ _).symm).trans (map_add R _ _).symm
    _ = _ := (congrArg R hOrder).trans (map_zero R)

#print axioms nativeKellerMixedBarExteriorTotalLeftSeamLeibniz_cross21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
