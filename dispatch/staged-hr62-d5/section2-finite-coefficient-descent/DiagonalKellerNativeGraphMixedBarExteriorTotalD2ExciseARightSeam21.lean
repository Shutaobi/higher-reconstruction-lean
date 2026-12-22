import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalARightSeamRosters21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalInsideARightSeamD2Cross21
import HigherReconstruction.DiagonalKellerNativeGraphMixedBarExteriorTotalD2Roster21

/-! Remove the entire opposite pure-A/right-seam sector from the
actual square on one Total cell. In each original pure A row only
the second right seam is removed; in the original right-seam row
only the second pure A block is removed. All first occurrences
and all other second occurrences retain their original order. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M) (a : S) (b : T)

private theorem nativeARightSeam_sum_add21 {X Y : Type*} [AddCommMonoid Y]
    (as : List X) (h g : X → Y) :
    (as.map (fun A => h A+g A)).sum=(as.map h).sum+(as.map g).sum := by
  induction as with
  | nil => simp only [List.map_nil,List.sum_nil,zero_add]
  | cons v as ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact add_add_add_comm _ _ _ _

private theorem nativeARightSeam_sum_opposite21 {X Y : Type*} [AddCommMonoid Y]
    (as : List X) (h g : X → Y) (cancel : ∀ A, h A+g A=0) :
    (as.map h).sum+(as.map g).sum=0 := by
  induction as with
  | nil => simp only [List.map_nil,List.sum_nil,zero_add]
  | cons v as ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (add_add_add_comm _ _ _ _).trans
      ((congrArg₂ (fun a b => a+b) (cancel v) ih).trans (zero_add (0:Y)))

theorem nativeKellerMixedBarExteriorTotalD2_put_exciseARightSeam21
    {n : ℤ} {c a₁ : S} {b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S c a₁) (u : NativeHochShape31 T b₀ b₁) (j m p r : ℤ)
    (e : nativeKellerMixedBarExteriorDegree21
      (⟨c,b₂,v,m,.cons (z:=b₂) p u⟩ : NativeGraphKellerIndex21 b₀ a₁) j r=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨c,b₂,v,m,.cons (z:=b₂) p u⟩
    let i : NativeKellerMixedBarExteriorIndex21 S T n := ⟨b₀,a₁,I,j,r,e⟩
    let as := nativeKellerMixedBarPureASides21 (L:=L) v
    let fA (A : NativeKellerBarSideFace21 L v) :=
      nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i (nativeKellerMixedInternalFaceFromA21 F I A)
    let fR := nativeKellerMixedBarExteriorTotalInteriorFace21 F a b n i
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) v u m p)
    let lo {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalBeforePureA21 F a b N z
    let aa {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalPureABlock21 F a b N z
    let middle {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalBetweenAAndRightSeam21 F a b N z
    let seam {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalRightSeamBlock21 F a b N z
    let tail {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :=
      nativeKellerMixedBarExteriorTotalAfterRightSeam21 F a b N z
    ∀ x : NativeKellerMixedBarGradedExteriorCell21 F a b n i,
      let read (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i)
          (g : NativeKellerMixedBarExteriorTotalFace21 F a b (n+1) f.target) :=
        nativeKellerMixedBarExteriorTotalFaceRead21 F a b g (f.linear x)
      let row (f : NativeKellerMixedBarExteriorTotalFace21 F a b n i) :=
        ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) f.target).map (read f)).sum
      let keepA (A : NativeKellerBarSideFace21 L v) :=
        let z := (fA A).target
        ((lo z ++ (aa z ++ (middle z ++ tail z))).map (read (fA A))).sum
      let keepR :=
        let z := fR.target
        ((lo z ++ (middle z ++ (seam z ++ tail z))).map (read fR)).sum
      nativeKellerMixedBarExteriorTotalD21 F a b (n+1)
          (nativeKellerMixedBarExteriorTotalD21 F a b n (nativeKellerMixedBarExteriorTotalPut21 F a b n i x)) =
        (lo i |>.map row).sum + ((as.map keepA).sum +
          ((middle i |>.map row).sum + (keepR+(tail i |>.map row).sum))) := by
  intro I i as fA fR lo aa middle seam tail x read row keepA keepR
  let fAR (A : NativeKellerBarSideFace21 L v) :=
    nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) (fA A).target
      (nativeKellerMixedRightSeamFace21 F (b₂:=b₂) A.target u m p)
  let fRA (A : NativeKellerBarSideFace21 L v) :=
    nativeKellerMixedBarExteriorTotalInteriorFace21 F a b (n+1) fR.target
      (nativeKellerMixedInternalFaceFromA21 F fR.target.inner A)
  let valAR (A : NativeKellerBarSideFace21 L v) := read (fA A) (fAR A)
  let valRA (A : NativeKellerBarSideFace21 L v) := read fR (fRA A)
  have hs {N : ℤ} (z : NativeKellerMixedBarExteriorIndex21 S T N) :
      nativeKellerMixedBarExteriorTotalFaces21 F a b N z =
        lo z ++ (aa z ++ (middle z ++ (seam z ++ tail z))) :=
    nativeKellerMixedBarExteriorTotalFaces_splitARightSeam21 F a b N z
  have hs₀ : seam i=[fR] := rfl
  have hsA (A : NativeKellerBarSideFace21 L v) : seam (fA A).target=[fAR A] := rfl
  have hARank : aa fR.target=as.map fRA := rfl
  have hFirst : nativeKellerMixedBarExteriorTotalFaces21 F a b n i =
      lo i ++ (as.map fA ++ (middle i ++ (fR::tail i))) := by
    rw [hs i,hs₀]
  have hrowA (A : NativeKellerBarSideFace21 L v) : row (fA A)=keepA A+valAR A := by
    let z := (fA A).target
    change ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) z).map (read (fA A))).sum =
      ((lo z ++ (aa z ++ (middle z ++ tail z))).map (read (fA A))).sum+read (fA A) (fAR A)
    rw [hs z,hsA A]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
    ac_rfl
  have hrowR : row fR=keepR+(as.map valRA).sum := by
    let z := fR.target
    change ((nativeKellerMixedBarExteriorTotalFaces21 F a b (n+1) z).map (read fR)).sum =
      ((lo z ++ (middle z ++ (seam z ++ tail z))).map (read fR)).sum+(as.map valRA).sum
    rw [hs z,hARank]
    simp only [List.map_append,List.sum_append,List.map_map]
    ac_rfl
  have hASum : (as.map (fun A => row (fA A))).sum=(as.map keepA).sum+(as.map valAR).sum :=
    (congrArg List.sum (congrArg (List.map · as) (funext hrowA))).trans
      (nativeARightSeam_sum_add21 as keepA valAR)
  have hPair (A : NativeKellerBarSideFace21 L v) : valAR A+valRA A=0 := by
    simpa only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.zero_apply] using
      LinearMap.congr_fun (nativeKellerMixedBarExteriorTotalInsideARightSeam_disjointCross21 F a b
        (b₂:=b₂) u A j m p r e) x
  have hCancel : (as.map valAR).sum+(as.map valRA).sum=0 :=
    nativeARightSeam_sum_opposite21 as valAR valRA hPair
  have hD := nativeKellerMixedBarExteriorTotalD2_put_roster21 F a b n i x
  change _ = ((nativeKellerMixedBarExteriorTotalFaces21 F a b n i).map row).sum at hD
  rw [hFirst] at hD
  calc
    _ = (lo i |>.map row).sum +
      ((as.map (fun A => row (fA A))).sum + ((middle i |>.map row).sum + (row fR+(tail i |>.map row).sum))) := by
        simpa only [List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons] using hD
    _ = ((lo i |>.map row).sum + ((as.map keepA).sum +
          ((middle i |>.map row).sum + (keepR+(tail i |>.map row).sum)))) +
        ((as.map valAR).sum+(as.map valRA).sum) := by
      rw [hASum,hrowR]
      ac_rfl
    _ = _ := by rw [hCancel,add_zero]

#print axioms nativeKellerMixedBarExteriorTotalD2_put_exciseARightSeam21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
