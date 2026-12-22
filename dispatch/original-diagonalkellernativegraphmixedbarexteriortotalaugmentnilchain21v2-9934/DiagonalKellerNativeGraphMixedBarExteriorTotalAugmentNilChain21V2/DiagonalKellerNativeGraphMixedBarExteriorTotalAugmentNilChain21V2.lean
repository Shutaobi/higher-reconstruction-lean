import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalAugment21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD21V2
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarZeroAugChain21

/-! The actual total differential restricts at the nil/nil cell to
the original arity-zero tensor differential after its two scalar
unitors. The endpoint exterior degrees remain arbitrary. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private def totalNilIndex21 {n : ℤ} (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n) :
    NativeKellerMixedBarExteriorIndex21 S T n :=
  ⟨d,c,⟨c,d,.nil c,m,.nil d⟩,j,r,by
    change j+((0+(m+0))+0+r)=n
    omega⟩

private def totalNilPack21 (c : S) (d : T) (j m r : ℤ)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    NativeKellerMixedBarExteriorCell21 F a b (⟨c,d,.nil c,m,.nil d⟩ : NativeGraphKellerIndex21 d c) j r :=
  o ⊗ₜ[k] (((nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit) ⊗ₜ[k]
    (x ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit)) ⊗ₜ[k] y)

private theorem totalZeroPure_innerDegree21 {n : ℤ} (c : S) (d : T) (j m r p : ℤ)
    (e₀ : m+r=p) (e₁ : j+p=n) (e : j+(m+r)=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    nativeKellerMixedBarZeroPure21 F a b n ⟨c,d,j,m,r,p,e₀,e₁⟩ o x y =
      nativeKellerMixedBarZeroPure21 F a b n (nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r e) o x y := by
  subst p
  rfl

private theorem totalNil_twistLinear21 {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (p : ℤ) (f : V →ₗ[k] W) (x : V) :
    (twist p f) x=twist p (f x) := by
  by_cases h : p%2=0
  · simp only [twist,if_pos h]
  · simp only [twist,if_neg h,LinearMap.neg_apply]

private theorem totalNil_faces21 {n : ℤ} (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n) :
    let i := totalNilIndex21 c d j m r e
    nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      [nativeKellerMixedBarExteriorTotalLeftD21 F a b n i,
       nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceMiddleD21 F i.inner),
       nativeKellerMixedBarExteriorTotalRightD21 F a b n i] :=
  rfl

theorem nativeKellerMixedBarExteriorTotalZeroProjectD_nil_pure21 {n : ℤ}
    (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    let i := totalNilIndex21 c d j m r e
    let t₀ := nativeKellerMixedBarExteriorTotalPut21 F a b n i (totalNilPack21 F a b c d j m r o x y)
    nativeKellerMixedBarExteriorTotalZeroProject21 F a b (n+1) (nativeKellerMixedBarExteriorTotalD21 F a b n t₀) =
      nativeKellerMixedBarZeroD21 F a b n (nativeKellerMixedBarExteriorTotalZeroProject21 F a b n t₀) := by
  intro i t₀
  let t₁ := totalNilPack21 F a b c d j m r o x y
  let J := nativeKellerMixedInternalFaceMiddleD21 F i.inner
  let fL := nativeKellerMixedBarExteriorTotalLeftD21 F a b n i
  let fM := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i J
  let fR := nativeKellerMixedBarExteriorTotalRightD21 F a b n i
  let read := fun G : NativeKellerMixedBarExteriorTotalFace21 F a b n i =>
    nativeKellerMixedBarExteriorTotalFaceRead21 F a b G
  let P := nativeKellerMixedBarExteriorTotalZeroProject21 F a b (n+1)
  let i₀ := nativeKellerMixedBarExteriorTotalZeroIndex21 c d j m r e
  let do₀ := (L.hom c a).d j o
  let dx := (M.hom d (F.obj c)).d m x
  let dy := (M.hom b d).d r y
  let vL := nativeKellerMixedBarZeroPure21 F a b (n+1) i₀.raiseLeft do₀ x y
  let vM := nativeKellerMixedBarZeroPure21 F a b (n+1) i₀.raiseMiddle o dx y
  let vR := nativeKellerMixedBarZeroPure21 F a b (n+1) i₀.raiseRight o x dy
  have eL : j+1+(m+r)=n+1 := by omega
  have eM : j+(m+1+r)=n+1 := by omega
  have eR : j+(m+(r+1))=n+1 := by omega
  let α := nativeHochPureTensor31 (L:=L) (.nil c) PUnit.unit
  let β := nativeHochPureTensor31 (L:=M) (.nil d) PUnit.unit
  let q := α ⊗ₜ[k] (x ⊗ₜ[k] β)
  let O := (L.hom c a).X j
  let R := (M.hom b d).X r
  have hL₀ : fL.linear t₁=totalNilPack21 F a b c d (j+1) m r do₀ x y :=
    nativeKellerMixedBarExteriorLeftOutsideD_pure21 F a b i.inner j r o (q ⊗ₜ[k] y)
  have hL : P (read fL t₁)=vL :=
    (congrArg (fun z => P (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fL.target z)) hL₀).trans
      (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d (j+1) m r fL.target.total eL do₀ x y)
  let carry := nativeKellerMixedBarExteriorCarryInside21 F a b i.inner J j r
  have hmid : J.linear q=α ⊗ₜ[k] (dx ⊗ₜ[k] β) := by
    have h₀ : twist (nativeHochDeg31 (.nil c)) dx=dx := by
      change twist (0 : ℤ) dx=dx
      simp only [twist,if_pos (show (0 : ℤ)%2=0 by decide)]
    exact (nativeKellerMixedMiddleTensorD_pure21 F (.nil c) (.nil d) α x β).trans
      (congrArg (fun z => α ⊗ₜ[k] (z ⊗ₜ[k] β)) h₀)
  have hM₀ : carry t₁=totalNilPack21 F a b c d j (m+1) r o dx y := by
    change TensorProduct.map (LinearMap.id : O →ₗ[k] O)
        (TensorProduct.map J.linear (LinearMap.id : R →ₗ[k] R)) (o ⊗ₜ[k] (q ⊗ₜ[k] y)) = _
    simp only [TensorProduct.map_tmul,LinearMap.id_apply]
    exact congrArg (fun z => o ⊗ₜ[k] (z ⊗ₜ[k] y)) hmid
  let postM := P.comp (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fM.target)
  have hM₁ : postM (totalNilPack21 F a b c d j (m+1) r o dx y)=vM :=
    (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d j (m+1) r fM.target.total eM o dx y).trans
      (totalZeroPure_innerDegree21 F a b c d j (m+1) r (m+r+1) i₀.raiseMiddle.inner_eq
        i₀.raiseMiddle.outer_eq eM o dx y).symm
  have hM : P (read fM t₁)=twist j vM := by
    change postM ((twist j carry) t₁)=_
    rw [totalNil_twistLinear21,twist_map,hM₀,hM₁]
  let raw := nativeKellerMixedBarExteriorRightRawOutsideD21 F a b i.inner j r
  have hR₀ : raw t₁=totalNilPack21 F a b c d j m (r+1) o x dy :=
    nativeKellerMixedBarExteriorRightRawOutsideD_pure21 F a b i.inner j r o q y
  let postR := P.comp (nativeKellerMixedBarExteriorTotalPut21 F a b (n+1) fR.target)
  have hR₁ : postR (totalNilPack21 F a b c d j m (r+1) o x dy)=vR :=
    (nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d j m (r+1) fR.target.total eR o x dy).trans
      (totalZeroPure_innerDegree21 F a b c d j m (r+1) (m+r+1) i₀.raiseRight.inner_eq
        i₀.raiseRight.outer_eq eR o x dy).symm
  have ePhase : j+nativeGraphKellerCellOutDegree21 i.inner 0=j+m := by
    change j+((0+(m+0))+0)=j+m
    omega
  have hR : P (read fR t₁)=twist (j+m) vR := by
    change postR ((twist (j+nativeGraphKellerCellOutDegree21 i.inner 0) raw) t₁)=_
    rw [ePhase,totalNil_twistLinear21,twist_map,hR₀,hR₁]
  have hp : nativeKellerMixedBarExteriorTotalZeroProject21 F a b n t₀ =
      nativeKellerMixedBarZeroPure21 F a b n i₀ o x y :=
    nativeKellerMixedBarExteriorTotalZeroProject_nil_pure21 F a b c d j m r i.total e o x y
  have hs : P (nativeKellerMixedBarExteriorTotalD21 F a b n t₀)=
      P (read fL t₁)+(P (read fM t₁)+P (read fR t₁)) := by
    change P (nativeKellerMixedBarExteriorTotalD21 F a b n
      (nativeKellerMixedBarExteriorTotalPut21 F a b n i t₁))=_
    rw [nativeKellerMixedBarExteriorTotalD_put21]
    unfold nativeKellerMixedBarExteriorTotalDCell21
    rw [totalNil_faces21 F a b c d j m r e]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,LinearMap.add_apply,map_add]
    rfl
  calc
    _ = P (read fL t₁)+(P (read fM t₁)+P (read fR t₁)) := hs
    _ = vL+(twist j vM+twist (j+m) vR) := by rw [hL,hM,hR]
    _ = nativeKellerMixedBarZeroD21 F a b n (nativeKellerMixedBarZeroPure21 F a b n i₀ o x y) :=
      (add_assoc _ _ _).symm.trans (nativeKellerMixedBarZeroD_pure21 F a b n i₀ o x y).symm
    _ = _ := congrArg (nativeKellerMixedBarZeroD21 F a b n) hp.symm

theorem nativeKellerMixedBarExteriorTotalAugmentD_nil_pure21 {n : ℤ}
    (c : S) (d : T) (j m r : ℤ) (e : j+(m+r)=n)
    (o : (L.hom c a).X j) (x : (M.hom d (F.obj c)).X m) (y : (M.hom b d).X r) :
    let t₀ := nativeKellerMixedBarExteriorTotalPut21 F a b n (totalNilIndex21 c d j m r e)
      (totalNilPack21 F a b c d j m r o x y)
    nativeKellerMixedBarExteriorTotalAugment21 F a b (n+1) (nativeKellerMixedBarExteriorTotalD21 F a b n t₀) =
      (M.hom b (F.obj a)).d n (nativeKellerMixedBarExteriorTotalAugment21 F a b n t₀) := by
  intro t₀
  change nativeKellerMixedBarZeroAug21 F a b (n+1) (nativeKellerMixedBarExteriorTotalZeroProject21 F a b (n+1)
    (nativeKellerMixedBarExteriorTotalD21 F a b n t₀)) =
      (M.hom b (F.obj a)).d n (nativeKellerMixedBarZeroAug21 F a b n
        (nativeKellerMixedBarExteriorTotalZeroProject21 F a b n t₀))
  rw [nativeKellerMixedBarExteriorTotalZeroProjectD_nil_pure21 F a b c d j m r e o x y]
  exact LinearMap.congr_fun (nativeKellerMixedBarZeroAugD_comp21 F a b n)
    (nativeKellerMixedBarExteriorTotalZeroProject21 F a b n t₀)

#print axioms nativeKellerMixedBarExteriorTotalZeroProjectD_nil_pure21
#print axioms nativeKellerMixedBarExteriorTotalAugmentD_nil_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
