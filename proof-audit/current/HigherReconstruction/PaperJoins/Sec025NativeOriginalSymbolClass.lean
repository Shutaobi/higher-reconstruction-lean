import HigherReconstruction.PaperJoins.Sec025NativeSameRosterUnaryBinary
import HigherReconstruction.PaperJoins.Sec025NativeHomotopyOuter

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

private theorem rosterHit_long25 (h : TermsAt (Table.single U) (-1)) (l r t : List A)
    (a b c : A) : N.nativeHit25 h l (a::b::c::t) r = 0 := by
  simp [nativeHit25, insertAt, RawDG.m]

private theorem rosterAll_nil25 (h : TermsAt (Table.single U) (-1)) (l : List A) :
    N.nativeAll25 h l [] = 0 := by simp [nativeAll25, nativeStart25, splits, nativeHit_empty25]

private theorem rosterAll_cons25 (h : TermsAt (Table.single U) (-1)) (l s : List A) (a : A) :
    N.nativeAll25 h l (a::s) = N.nativeStart25 h l (a::s) + N.nativeAll25 h (l++[a]) s := by
  simp [nativeAll25, splits, List.map_map, Function.comp_def, List.append_assoc]

private theorem rosterStart_one25 (h : TermsAt (Table.single U) (-1)) (l : List A) (a : A) :
    N.nativeStart25 h l [a] = N.nativeHit25 h l [a] [] := by
  simp [nativeStart25, splits, nativeHit_empty25]

private theorem rosterStart_two25 (h : TermsAt (Table.single U) (-1))
    (l s : List A) (a b : A) : N.nativeStart25 h l (a::b::s) =
      N.nativeHit25 h l [a] (b::s) + N.nativeHit25 h l [a,b] s := by
  cases s with
  | nil => simp [nativeStart25, splits, nativeHit_empty25]
  | cons c t =>
    have longTail (ps : List (List A × List A)) :
        (ps.map (fun (m,r) => N.nativeHit25 h l (a::b::c::m) r)).sum = 0 := by
      induction ps with
      | nil => rfl
      | cons pr ps ih =>
        rcases pr with ⟨m,r⟩
        rw [List.map_cons, List.sum_cons]
        exact (congrArg₂ (· + ·) (N.rosterHit_long25 h l r m a b c) ih).trans (zero_add _)
    simp [nativeStart25, splits, nativeHit_empty25, List.map_map, Function.comp_def, longTail]

def nativeLast25 (h : TermsAt (Table.single U) (-1)) :
    (l : List A) → List A → Letters k A
  | _,[] => 0
  | l,[a] => koszulSign k (degree g l) •
      D.mul (N.nativeHomotopyLetter21 h l) (Finsupp.single a 1)
  | l,a::b::s => nativeLast25 h (l++[a]) (b::s)

private theorem nativeLast_snoc25 (h : TermsAt (Table.single U) (-1))
    (l r : List A) (z : A) : N.nativeLast25 h l (r++[z]) =
    koszulSign k (degree g (l++r)) •
      D.mul (N.nativeHomotopyLetter21 h (l++r)) (Finsupp.single z 1) := by
  induction r generalizing l with
  | nil => simp [nativeLast25]
  | cons a r ih =>
    cases r with
    | nil => simp [nativeLast25]
    | cons b r => simpa [nativeLast25, List.append_assoc] using ih (l++[a])

private theorem hitFinalOriginal25 (h : TermsAt (Table.single U) (-1)) (l : List A)
    (a : A) {n : ℤ} (e : (N.nativeHomotopyWalk21 l).deg +
      (g a+1-1+0)+(-1)+1=n) :
    N.encode n (Walk.finalFace (L:=Table.single U) (x:=()) (p:=g a+1) h (N.nativeHomotopyWalk21 l) (N.nativeFaceLift25 a) e) =
      N.nativeLast25 h l [a] := by
  have sign : koszulSign k ((N.nativeHomotopyWalk21 l).deg+(-1)) =
      -koszulSign k (degree g l) := by
    rw [N.nativeHomotopyWalk_degree21, koszulSign_add]
    have negone : koszulSign k (-1) = -1 := by norm_num [koszulSign]
    rw [negone, mul_neg_one]
  change N.encode n (-(DiagonalWeights.twist ((N.nativeHomotopyWalk21 l).deg+(-1))
      (U.m (by omega) (h (N.nativeHomotopyWalk21 l) rfl) (N.nativeFaceLift25 a)))) =
    koszulSign k (degree g l) • D.mul (N.encode _ (h (N.nativeHomotopyWalk21 l) rfl)) (Finsupp.single a 1)
  rw [twist_as_sign (k:=k), map_neg, map_smul, sign, neg_smul, neg_neg,
      N.mul, N.nativeFaceLiftEncode25]

private theorem nativeWalk_snoc25 (l : List A) (a : A) :
    N.nativeHomotopyWalk21 (l++[a]) =
      (N.nativeHomotopyWalk21 l).append (.cons (N.nativeFaceLift25 a) (.nil ())) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    exact congrArg (fun tail : Walk (Table.single U) () () =>
      (Walk.cons (N.nativeFaceLift25 b) tail : Walk (Table.single U) () ())) ih

private theorem encodeScan_prefix_change25 (h : TermsAt (Table.single U) (-1))
    {v v' : Walk (Table.single U) () ()} (u : Walk (Table.single U) () ())
    (eq : v=v') {n : ℤ} (e : v.deg+u.deg+(-1)+1=n) (e' : v'.deg+u.deg+(-1)+1=n) :
    N.encode n (Walk.scan h v u e) = N.encode n (Walk.scan h v' u e') := by
  cases eq
  rfl

theorem nativeScan_sites25 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l s : List A) {n : ℤ}
    (e : (N.nativeHomotopyWalk21 l).deg + (N.nativeHomotopyWalk21 s).deg+(-1)+1=n) :
    N.encode n (Walk.scan h (N.nativeHomotopyWalk21 l) (N.nativeHomotopyWalk21 s) e) =
      N.nativeAll25 h l s + N.nativeLast25 h l s := by
  induction s generalizing l n with
  | nil =>
    change N.encode n (Walk.scan h (N.nativeHomotopyWalk21 l) (.nil ()) _) = _
    rw [Walk.scan_nil, map_zero, N.rosterAll_nil25]
    simp [nativeLast25]
  | cons a s ih =>
    cases s with
    | nil =>
      change N.encode n (Walk.scan h (N.nativeHomotopyWalk21 l)
        (.cons (N.nativeFaceLift25 a) (.nil ())) _) = _
      rw [Walk.scan_cons, map_add, map_add, Walk.following_nil, Walk.scan_nil, map_zero, add_zero,
        N.rosterAll_cons25, N.rosterAll_nil25, N.rosterStart_one25, add_zero]
      exact congrArg₂ (fun u v : Letters k A => u+v)
        (N.nativeHit_inside25 h hm l [] a e) (N.hitFinalOriginal25 h l a e)
    | cons b s =>
      have ec : (N.nativeHomotopyWalk21 (l++[a])).deg +
          (N.nativeHomotopyWalk21 (b::s)).deg+(-1)+1=n := by
        simp only [N.nativeHomotopyWalk_degree21] at e ⊢
        have dl : degree g (l++[a]) = degree g l + g a := by simp [degree]
        have ds : degree g (a::b::s) = g a + degree g (b::s) := rfl
        omega
      have recur (er : ((N.nativeHomotopyWalk21 l).append
          (.cons (N.nativeFaceLift25 a) (.nil ()))).deg +
          (N.nativeHomotopyWalk21 (b::s)).deg+(-1)+1=n) :
          N.encode n (Walk.scan h ((N.nativeHomotopyWalk21 l).append
            (.cons (N.nativeFaceLift25 a) (.nil ()))) (N.nativeHomotopyWalk21 (b::s)) er) =
          N.nativeAll25 h (l++[a]) (b::s) + N.nativeLast25 h (l++[a]) (b::s) :=
        (N.encodeScan_prefix_change25 h (N.nativeHomotopyWalk21 (b::s))
          (N.nativeWalk_snoc25 l a).symm er ec).trans (ih (l:=l++[a]) (n:=n) ec)
      change N.encode n (Walk.scan h (N.nativeHomotopyWalk21 l)
        (.cons (N.nativeFaceLift25 a) (.cons (N.nativeFaceLift25 b) (N.nativeHomotopyWalk21 s) : Walk (Table.single U) () ())) _) = _
      rw [Walk.scan_cons, map_add, map_add, Walk.following_cons]
      have er : ((N.nativeHomotopyWalk21 l).append
          (.cons (N.nativeFaceLift25 a) (.nil ()))).deg +
          (N.nativeHomotopyWalk21 (b::s)).deg+(-1)+1=n :=
        (congrArg (fun v : Walk (Table.single U) () () =>
          v.deg+(N.nativeHomotopyWalk21 (b::s)).deg+(-1)+1) (N.nativeWalk_snoc25 l a).symm).trans ec
      calc
        _ = (N.nativeHit25 h l [a] (b::s) + N.nativeHit25 h l [a,b] s) +
            (N.nativeAll25 h (l++[a]) (b::s) + N.nativeLast25 h (l++[a]) (b::s)) :=
          congrArg₂ (fun u v : Letters k A => u+v)
            (congrArg₂ (fun u v : Letters k A => u+v)
              (N.nativeHit_inside25 h hm l (b::s) a e) (N.nativeHit_collapse25 h hm l s a b e))
            (recur er)
        _ = _ := by
          rw [N.rosterAll_cons25 h l (b::s) a, N.rosterStart_two25 h l s a b]
          change _ = _ + N.nativeLast25 h (l++[a]) (b::s)
          abel

theorem nativeInputScan25 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h) (w : List A) :
    N.encode _ (Walk.scan h (.nil ()) (N.nativeHomotopyWalk21 w) rfl) =
      corestrict (N.nativeHomotopyOp21 h (D.b (word w))) + N.nativeLast25 h [] w := by
  rw [N.nativeAll_reads_original_b25]
  exact N.nativeScan_sites25 h hm [] w rfl

theorem nativeInputLast25 (h : TermsAt (Table.single U) (-1)) (hm : Multilinear h)
    (l : List A) (z : A) :
    N.encode _ (Walk.scan h (.nil ()) (N.nativeHomotopyWalk21 (l++[z])) rfl) =
      corestrict (N.nativeHomotopyOp21 h (D.b (word (l++[z])))) +
      koszulSign k (degree g l) •
        D.mul (N.nativeHomotopyLetter21 h l) (Finsupp.single z 1) := by
  simpa only [N.nativeLast_snoc25, List.nil_append] using N.nativeInputScan25 h hm (l++[z])

#print axioms nativeInputScan25
#print axioms nativeInputLast25
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Frame
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Terms
open PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open HigherReconstruction.Characteristic.DiagonalBar.Paint.MonoObject
universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ}
    {D : RawDG k g} {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)

private theorem nativeSignNegInput25 (i : ℤ) : koszulSign k (-i) = koszulSign k i := by
  have h1 : koszulSign k (-i) * koszulSign k i = 1 := by
    rw [← koszulSign_add,neg_add_cancel,sign_zero]
  calc
    koszulSign k (-i) = koszulSign k (-i) * (koszulSign k i * koszulSign k i) := by
      rw [sign_square,mul_one]
    _ = koszulSign k i := by rw [← mul_assoc,h1,one_mul]

private theorem nativeFrontRaw25 (h : TermsAt (Table.single U) (-1)) (a : A) (s : List A)
    {n : ℤ} (e : (N.nativeHomotopyWalk21 (a::s)).deg+(-1)+1=n) :
    N.encode n (Walk.front h (N.nativeHomotopyWalk21 (a::s)) e) =
    koszulSign k (g a) •
      D.mul (Finsupp.single a 1) (N.nativeHomotopyLetter21 h s) := by
  have degPair : (g a+1)+((N.nativeHomotopyWalk21 s).deg+(-1))=n := by
    rw [N.nativeHomotopyWalk_degree21] at e ⊢
    have wd : degree g (a::s) = g a + degree g s := rfl
    omega
  change N.encode n (DiagonalWeights.twist ((-1:ℤ)*((g a+1)-1))
    (U.m degPair (N.nativeFaceLift25 a) (h (N.nativeHomotopyWalk21 s) rfl))) =
    koszulSign k (g a) • D.mul (Finsupp.single a 1)
      (N.encode _ (h (N.nativeHomotopyWalk21 s) rfl))
  rw [twist_as_sign (k:=k),map_smul,N.mul,N.nativeFaceLiftEncode25,
    add_sub_cancel_right,neg_one_mul,nativeSignNegInput25]

private theorem nativeScanIndex25 (h : TermsAt (Table.single U) (-1)) (w : List A)
    {n : ℤ} (e : (Walk.nil () : Walk (Table.single U) () ()).deg +
      (N.nativeHomotopyWalk21 w).deg+(-1)+1=n) :
    N.encode n (Walk.scan h (.nil ()) (N.nativeHomotopyWalk21 w) e) =
    N.encode _ (Walk.scan h (.nil ()) (N.nativeHomotopyWalk21 w) rfl) := by
  cases e
  rfl

private theorem nativeReadSymbolEncoded25 (c : Cycle (Table.single U) 0) (w : List A)
    {n : ℤ} (e : (N.nativeHomotopyWalk21 w).deg+0=n) :
    N.encode n (c.terms (N.nativeHomotopyWalk21 w) e) =
      read (symbolAt N c).val w := by
  have dw : (N.nativeHomotopyWalk21 w).deg = Terms.wt (w.map (fun a => g a+1)) := by
    unfold nativeHomotopyWalk21
    apply mono_degree
  have pn : Terms.wt (w.map (fun a => g a+1)) = n := by omega
  cases pn
  have tc := N.Taylor_encode (symbolAt N c) _ (N.nativeHomotopyInputs21 w)
  rw [N.letters_nativeHomotopyInputs21,symbolAt_eq] at tc
  exact tc

private theorem nativeSplitLast25 (a : A) (s : List A) : ∃ l b, a::s = l++[b] := by
  induction s generalizing a with
  | nil => exact ⟨[],a,rfl⟩
  | cons b s ih =>
    obtain ⟨l,c,q⟩ := ih b
    exact ⟨a::l,c,congrArg (List.cons a) q⟩

private theorem nativeReadDiffEven25 (h : TermsAt (Table.single U) (-1)) (w : List A) :
    read (D.bar.diff (-2) (N.nativeHomotopyOp21 h)) w =
      corestrict (D.b (N.nativeHomotopyOp21 h (word w))) -
        corestrict (N.nativeHomotopyOp21 h (D.b (word w))) := by
  have sg : koszulSign k (-2) = 1 := by
    rw [show (-2:ℤ)=(-1)+(-1) by decide,koszulSign_add,sign_square]
  rw [D.bar.diff_eq,sg,one_smul]
  change corestrict ((D.b.comp (N.nativeHomotopyOp21 h) -
    (N.nativeHomotopyOp21 h).comp D.b) (word w)) = _
  rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,map_sub]

/-- The actual all-word original Walk nullhomotopy, not just its empty
component, yields the same native bar class of the two concrete symbols on
the one fixed frame N. No abstract Hoch model, chosen side, or desired
equality is a hypothesis. -/
theorem nativeSymbolAt_respectsCohomologous25 (c e : Cycle (Table.single U) 0)
    (p : Cohomologous c e) :
    D.bar.cls (-1) (symbolAt N c) = D.bar.cls (-1) (symbolAt N e) := by
  obtain ⟨h,hm,hh⟩ := p
  let Z := symbolAt N c - symbolAt N e
  have rawSub (w : List A) : read Z.val w =
      read (symbolAt N c).val w - read (symbolAt N e).val w := by
    change corestrict ((symbolAt N c).val (word w) - (symbolAt N e).val (word w)) =
      corestrict ((symbolAt N c).val (word w)) - corestrict ((symbolAt N e).val (word w))
    exact map_sub corestrict _ _
  have wordwise : ∀ w, read (D.bar.diff (-2) (N.nativeHomotopyOp21 h)) w =
      read Z.val w := by
    intro w
    rw [rawSub]
    cases w with
    | nil =>
      have hn := hh (n:=-1) (.nil ()) rfl
      rw [rhs_empty,sub_zero] at hn
      have hc := congrArg (N.encode 0) hn
      rw [map_sub] at hc
      rw [N.nativeHomotopy_diff_nil_walk21]
      rw [← N.nativeReadSymbolEncoded25 c [] rfl,← N.nativeReadSymbolEncoded25 e [] rfl]
      exact hc.symm
    | cons a s =>
      obtain ⟨l,z,ends⟩ := nativeSplitLast25 a s
      let v := N.nativeHomotopyWalk21 (a::s)
      let n := v.deg + (-1) + 1
      have he := congrArg (N.encode n) (hh (n:=v.deg+(-1)) v rfl)
      have deg0 : v.deg+0=n := by dsimp only [n]; omega
      have cc : N.encode n (c.terms v deg0) = read (symbolAt N c).val (a::s) :=
        N.nativeReadSymbolEncoded25 c (a::s) deg0
      have ee : N.encode n (e.terms v deg0) = read (symbolAt N e).val (a::s) :=
        N.nativeReadSymbolEncoded25 e (a::s) deg0
      have dd : N.encode n (((Table.single U).hom () ()).d (v.deg+(-1)) (h v rfl)) =
          D.d (N.nativeHomotopyLetter21 h (a::s)) := by
        change N.encode ((v.deg+(-1))+1) (U.c.d (v.deg+(-1)) (h v rfl)) =
          D.d (N.encode (v.deg+(-1)) (h v rfl))
        exact N.d (h v rfl)
      have fr : N.encode n (Walk.front h v rfl) = koszulSign k (g a) •
          D.mul (Finsupp.single a 1) (N.nativeHomotopyLetter21 h s) :=
        N.nativeFrontRaw25 h a s rfl
      have hs := N.nativeInputLast25 h hm l z
      rw [← ends] at hs
      have sc (q : (Walk.nil () : Walk (Table.single U) () ()).deg+v.deg+(-1)+1=n) :
          N.encode n (Walk.scan h (.nil ()) v q) =
          corestrict (N.nativeHomotopyOp21 h (D.b (word (a::s)))) +
            koszulSign k (degree g l) • D.mul (N.nativeHomotopyLetter21 h l) (Finsupp.single z 1) :=
        (N.nativeScanIndex25 h (a::s) q).trans hs
      rw [map_sub,map_sub,cc,ee,dd,Walk.rhs,map_add,fr,sc] at he
      rw [N.nativeReadDiffEven25,N.nativeOutputFirstLast25 h a z l s ends]
      rw [he]
      change D.d (N.nativeHomotopyLetter21 h (a::s)) - _ - _ - _ =
          D.d (N.nativeHomotopyLetter21 h (a::s)) - (_+(_+_))
      abel
  have hf := N.nativeHomotopyOp_form21 h
  have hz : Form g (-1) Z.val := Z.property.1
  have hd : Form g (-1) (D.bar.diff (-2) (N.nativeHomotopyOp21 h)) := by
    simpa using D.bar.diff_form hf
  have boundary : D.bar.diff (-2) (N.nativeHomotopyOp21 h) = Z.val :=
    calc
      _ = pack g (-1) (read (D.bar.diff (-2) (N.nativeHomotopyOp21 h))) := hd.read_pack.symm
      _ = pack g (-1) (read Z.val) := congrArg (pack g (-1)) (funext wordwise)
      _ = Z.val := hz.read_pack
  have eq0 : D.bar.cls (-1) Z = 0 := (D.bar.cls_zero Z).mpr ⟨N.nativeHomotopyOp21 h,hf,boundary⟩
  exact sub_eq_zero.mp (by simpa only [Z,map_sub] using eq0)

#print axioms nativeSymbolAt_respectsCohomologous25
end HigherReconstruction.Characteristic.DiagonalBar.Frame
end
