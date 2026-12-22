import HigherReconstruction.DiagonalWalkMappedFollowingRows31
import HigherReconstruction.DiagonalWalkNativeExactSlotRead31

/-! Read the three genuine face contributions at one exact native
slot mapped into the original scan. The grade comes from the
exact joined word; it is not inferred only from its length. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
variable {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
variable {x y : S} {a₀ b₀ c₀ z : T} {p r n : ℤ}

def nativeScanFaceValue31 (f : TermsAt M r) (V : Table.Walk M b₀ z)
    (a : (M.hom a₀ b₀).X p) (U : Table.Walk M c₀ a₀)
    (h : V.deg+(p-1+U.deg)+r+1=n) :
    ((M.hom c₀ z).X n) × ((M.hom c₀ z).X n) × ((M.hom c₀ z).X n) :=
  (inside f V a U h,
    (nativeFollowingFaceRows31 f V a U h).1.sum,
    (nativeFollowingFaceRows31 f V a U h).2.sum)

theorem nativeScanFaceValue_prefix_congr31 (f : TermsAt M r) {V V' : Table.Walk M b₀ z}
    (a : (M.hom a₀ b₀).X p) (U : Table.Walk M c₀ a₀)
    {h : V.deg+(p-1+U.deg)+r+1=n} {h' : V'.deg+(p-1+U.deg)+r+1=n}
    (e : V=V') : nativeScanFaceValue31 f V a U h = nativeScanFaceValue31 f V' a U h' := by
  subst V'
  rfl

def nativeMappedScanSlotValue31 (F : L.Embedding M) (f : TermsAt M r)
    {U : Table.Walk L x y} {j : ℕ} (s : NativeHochWalkSlot31 U j)
    (V : Table.Walk M (F.obj y) z) (h : V.deg+(U.map F).deg+r+1=n) :
    ((M.hom (F.obj x) z).X n) × ((M.hom (F.obj x) z).X n) × ((M.hom (F.obj x) z).X n) :=
  let C := NativeHochWalkSlot31.prepend31 V (NativeHochWalkSlot31.map31 F s)
  have hC : C.headWord.deg+(C.degree-1+C.tailWord.deg)+r+1=n := by
    have he : (C.headWord.append (.cons C.letter C.tailWord)).deg=(V.append (U.map F)).deg :=
      congrArg (fun W : Table.Walk M (F.obj x) z => W.deg) C.readsWord
    rw [deg_append,deg_cons,deg_append] at he
    omega
  nativeScanFaceValue31 f C.headWord C.letter C.tailWord hC

#print axioms nativeMappedScanSlotValue31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
