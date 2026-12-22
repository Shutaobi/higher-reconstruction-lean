import HigherReconstruction.DiagonalWalkNativeStructureInnerSigned31

/-! The original all-word prefix scan is the correctly twisted
single insertion of the actual dg operations plus its last output face. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {x y z : S} {p n : ℤ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

theorem scanNativeInner31 {f : TermsAt L (p+1)} (hf : Multilinear f) (u : Walk L x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+u.deg+(p+1)+1=n),
      scan f v u h =
        twist (v.deg+(p+1)) (beginnings f (nativeStructure31 L) v u (by omega)) +
          scanLast31 f v u h := by
  induction u with
  | nil =>
      intro z v h
      have hh : v.deg+0+(p+1+1)=n := by
        rw [deg_nil] at h
        omega
      have hb : beginnings f (nativeStructure31 L) v (.nil x) hh = 0 :=
        (beginnings_nil f (nativeStructure31 L) v hh).trans
          (endingsNativeMuEmpty31 hf v (by omega))
      change (0 : (L.hom x z).X n) =
        twist (v.deg+(p+1)) (beginnings f (nativeStructure31 L) v (.nil x) hh) + 0
      simp [hb,twist]
  | @cons d y q a u ih =>
      intro z v h
      let v' := v.append (.cons a (.nil d))
      let s := v.deg+(p+1)
      have h' : v'.deg+u.deg+(p+1)+1=n := by
        dsimp only [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have he : s+1*(q-1)=v'.deg+(p+1) := by
        dsimp [s,v']
        rw [deg_append,deg_cons,deg_nil]
        omega
      have hE : v.deg+0+(cons a u).deg+(p+1+1)=n := by rw [deg_cons];omega
      let A := endings f (nativeStructure31 L) v (.nil y) (.cons a u) hE
      let T := beginnings f (nativeStructure31 L) v' u (by omega : v'.deg+u.deg+(p+1+1)=n)
      let W := lastStep31 f v a u h
      let R := scanLast31 f v' u h'
      have hA : inside f v a u h + following f v a u h = twist s A+W :=
        insideFollowingNative31 hf v a u h
      have hT : scan f v' u h' = twist (v'.deg+(p+1)) T+R := ih v' h'
      have hB : beginnings f (nativeStructure31 L) v (.cons a u)
          (by omega : v.deg+(q-1+u.deg)+(p+1+1)=n) = A+twist (1*(q-1)) T :=
        beginnings_cons f (nativeStructure31 L) v a u (by omega)
      have hR : scanLast31 f v (.cons a u) h = W+R := scanLast31_cons f v a u h
      calc
        _ = (twist s A+W)+(twist (v'.deg+(p+1)) T+R) :=
          (scan_cons f v a u h).trans (congrArg₂ (·+·) hA hT)
        _ = (twist s A+twist (v'.deg+(p+1)) T)+(W+R) := by abel
        _ = twist s (A+twist (1*(q-1)) T)+(W+R) := by
          rw [nativeTwist_add31,nativeTwist_comp31,he]
        _ = _ := congrArg₂ (·+·) (congrArg (twist s) hB.symm) hR.symm

theorem scanNativeBrace31 {f : TermsAt L (p+1)} (hf : Multilinear f) (u : Walk L x y)
    (h : u.deg+(p+1)+1=n) :
    scan (n:=n) f (.nil y) u (by rw [deg_nil,zero_add];exact h) =
      twist (p+1) (brace (n:=n) f (nativeStructure31 L) u (by omega)) +
        scanLast31 (n:=n) f (.nil y) u (by rw [deg_nil,zero_add];exact h) := by
  have hN : (nil (L:=L) y).deg+u.deg+(p+1)+1=n := by rw [deg_nil,zero_add];exact h
  simpa only [brace,deg_nil,zero_add] using (scanNativeInner31 hf u (.nil y) hN)

#print axioms scanNativeInner31
#print axioms scanNativeBrace31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
