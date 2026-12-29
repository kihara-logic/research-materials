module

public import V14.Formula
public import V14.Effective

@[expose] public section

/-!
# Equation (9). Recovering a stage oracle from inside a later level

For 64 ≤ t < s and positive q,n,k ≤ H_t = ⌊t/16⌋, choose one row
whose entries 1,…,k name positions through t. Each must match n at
depth 2q. Bind the two positions for a < b before negating the entire
existence of a successful table at depth 2q+1. A single failed table
could never justify the required inequivalence.

The row exists by Lemma 9 with length k+1. Even at s=t+1, 2q+1 ≤ 4H_t
≤ ⌊s/4⌋, and the last permitted position t is still earlier than s.
`D.atom14` further checks that all arguments are positive ordinals.
Thus the same query about t gets the same answer in every later universe.
-/
namespace HFSplit.FO
open V14Audit Classical
noncomputable section
set_option maxHeartbeats 1600000

def G14 (s R i v : ℕ) := get s R (i+1) = ord v

def Select14 (s t k n d : ℕ) :=
  ∃ R < size s,
   (∀ a < k, ∃ v < s, G14 s R a v ∧ 0 < v ∧ v ≤ t ∧ Match14 s d v n) ∧
   (∀ a < k, ∀ b < k, ∀ v < s, ∀ u < s,
      a < b → G14 s R a v → G14 s R b u → ¬ Match14 s (d+1) v u)

theorem select14_iff {s t k n q} (hs : 64 ≤ t) (ht : t < s)
    (hq : 0 < q) (hn : 0 < n) (hk : 0 < k) (hqt : q ≤ t/16)
    (hnt : n ≤ t/16) (hkt : k ≤ t/16) :
    Select14 s t k n (2*q) ↔ stage t (query q n k) := by
  obtain ⟨a,b,c⟩ := decode_query hq hn hk
  rw [stage,a,b,c]
  let R := refs t q n
  have he {i} (hi : 0 < i) (hit : i ≤ t) := match14_iff (by omega : 33 ≤ s)
    (by omega : 2*q ≤ s/4) (hit.trans_lt ht) (by omega : n < s) hi
  have ho {i j} (hi : 0 < i) (hit : i ≤ t) (hjt : j ≤ t) := match14_iff (by omega : 33 ≤ s)
    (by omega : 2*q+1 ≤ s/4) (hit.trans_lt ht) (hjt.trans_lt ht) hi
  constructor
  · rintro ⟨r,_,h1,h2⟩
    choose f hf using fun i : Fin k => h1 i i.isLt
    have h (i) := (hf i).2.2
    let g (i : Fin k) : R := ⟨typ (2*q+1) (f i),mem_refs.mpr
      ⟨f i,(h i).1,(h i).2.1,(he (h i).1 (h i).2.1).mp (h i).2.2,rfl⟩⟩
    have inj : Function.Injective g := by
      intro i j hij
      by_contra hn'
      have neq (a b : Fin k) (hab : a < b) (heq : g a = g b) : False :=
        h2 _ a.isLt _ b.isLt _ (hf a).1 _ (hf b).1 hab
          (hf a).2.1 (hf b).2.1 ((ho (h a).1 (h a).2.1 (h b).2.1).mpr (congrArg Subtype.val heq))
      rcases lt_or_gt_of_ne hn' with hlt | hgt
      · exact neq i j hlt hij
      · exact neq j i hgt hij.symm
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g inj
  · intro h
    let e := (Finset.equivFinOfCardEq (s := R) rfl).symm
    let g := fun i : Fin k => e (Fin.castLE h i)
    choose f hf using fun i => mem_refs.mp (g i).property
    let row : Row (k+1) := Fin.cons 0 fun i => ord (f i)
    have hr : Fits (lim s) row := by
      intro i;cases i using Fin.cases with
      | zero => exact level_strict (show 0 < lim s+1 by omega)
      | succ i =>
        simp only [row,Fin.cons_succ]
        exact ord_lt (by have := (hf i).2.1;unfold lim;omega)
    obtain ⟨r,hr',hread⟩ := (lemma9 (by unfold lim;omega : 3 ≤ lim s)
      (by unfold lim;omega : k+1 ≤ lim s) row).mp hr
    rw [top_eq (by omega : 33 ≤ s)] at hr'
    have hg (i : Fin k) (v) : G14 s r i v ↔ f i = v := by
      have eq : get s r (i+1) = ord (f i) := by simpa [get,row] using hread i.succ
      rw [G14,eq,ord_strict.injective.eq_iff]
    refine ⟨r,hr',?_,?_⟩
    · intro a ha;let i : Fin k := ⟨a,ha⟩
      exact ⟨_,(hf i).2.1.trans_lt ht,(hg i _).mpr rfl,(hf i).1,(hf i).2.1,
        (he (hf i).1 (hf i).2.1).mpr (hf i).2.2.1⟩
    · intro a ha b hb v _ u _ hne h1 h2
      let i : Fin k := ⟨a,ha⟩
      let j : Fin k := ⟨b,hb⟩
      obtain rfl := (hg i v).mp h1
      obtain rfl := (hg j u).mp h2
      intro hm
      have eq := (ho (hf i).1 (hf i).2.1 (hf j).2.1).mp hm
      rw [(hf i).2.2.2,(hf j).2.2.2] at eq
      exact hne.ne (congrArg (@Fin.val R.card) (e.injective (Subtype.ext eq)))

variable {W : Type} {C : Ctx W} {x y z t q n k d : W → ℕ}
theorem D.g14 (hr : T C x) (hi : I C y) (hv : I C z) :
    D C fun w => G14 (C.s w) (x w) (y w) (z w) :=
  (hr.get (hi.1.succ (fun _ hw => by have := hi.2 _ hw;unfold lim at *;omega))).eq hv.obj

theorem D.selection14 (ht : I C t) (hk : I C k) (hn : I C n)
    (hns : ∀ w, C.ok w → n w < C.s w)
    (hd : I C d) (hw : ∀ w, C.ok w → d w+1 ≤ C.s w/4) :
    D C fun w => Select14 (C.s w) (t w) (k w) (n w) (d w) := by
  have hd' : Short C (fun w => d w+1) := ⟨hd.inc14
    (by intro w h;have := hw _ h;have := big _ h;unfold lim;omega),hw⟩
  have hh : Short C d := ⟨hd,fun _ h => (Nat.le_succ _).trans (hw _ h)⟩
  unfold Select14
  apply D.ex;apply D.and
  · apply D.al hk.up;apply D.past14
    apply D.and (D.g14 T.new.up.weaken.up I.last.weaken.up I.early)
    apply D.and (I.zero.lt I.early)
    apply D.and (I.early.le ht.up.up.weaken.up)
    exact D.match14 hh.up.up.weaken.up I.early hn.up.up.weaken.up (fun _ h => h.2)
      (fun _ h => hns _ h.1.1.1.1)
  · apply D.al hk.up;apply D.al hk.up.up.weaken
    apply D.allPast14;apply D.allPast14
    apply D.imp (I.last.weaken.up.weaken.up.up.lt I.last.weaken.up.up)
    apply D.imp (D.g14 T.new.up.weaken.up.weaken.up.up I.last.weaken.up.weaken.up.up I.early.up)
    apply D.imp (D.g14 T.new.up.weaken.up.weaken.up.up I.last.weaken.up.up I.early)
    exact (D.match14 hd'.up.up.weaken.up.weaken.up.up I.early.up I.early
      (fun _ h => h.1.2) (fun _ h => h.2)).not

theorem D.yes14 (ht : I C t) (hq : I C q) (hn : I C n) (hk : I C k)
    (h : ∀ w, C.ok w → 64 ≤ t w ∧ t w < C.s w ∧ 0 < q w ∧ 0 < n w ∧ 0 < k w ∧
      q w ≤ t w/16 ∧ n w ≤ t w/16 ∧ k w ≤ t w/16) :
    D C fun w => stage (t w) (query (q w) (n w) (k w)) := by
  apply (D.selection14 ht hk hn (by intro w hw;have := h _ hw;omega)
    (hq.scale14 2 (by intro w hw;have := h _ hw;unfold lim;omega))
    (by intro w hw;have := h _ hw;omega)).iff
  intro w hw
  obtain ⟨hs,ht',a,b,c,ha,hb,hc⟩ := h w hw
  exact select14_iff hs ht' a b c ha hb hc

def Tiny (C : Ctx W) (t x : W → ℕ) := T C x ∧ ∀ w, C.ok w → x w < level (t w/16)
theorem Tiny.up {U} {p : W → U → Prop} {f} (h : Tiny C t x) :
    Tiny (C.push p f) (fun w => t w.1) fun w => x w.1 :=
  ⟨h.1.up,fun _ hw => h.2 _ hw.1⟩
theorem Tiny.weaken {P} (h : Tiny C t x) : Tiny (C.assume P) t x :=
  ⟨h.1.weaken,fun _ hw => h.2 _ hw.1⟩

theorem D.atom14 (ht : I C t) (hs : ∀ w, C.ok w → 64 ≤ t w ∧ t w < C.s w)
    (hx : Tiny C t x) (hy : Tiny C t y) (hz : Tiny C t z) :
    D C fun w => atomX (stage (t w)) (x w) (y w) (z w) := by
  have he : D C fun w => ∃ q < lim (C.s w), ∃ n < lim (C.s w), ∃ k < lim (C.s w),
      (0 < q ∧ 0 < n ∧ 0 < k ∧ ord q = x w ∧ ord n = y w ∧ ord k = z w) ∧
      stage (t w) (query q n k) := by
    apply D.en;apply D.en;apply D.en
    apply D.guard
    · exact (I.zero.lt I.last.up.up).and ((I.zero.lt I.last.up).and ((I.zero.lt I.last).and
        ((I.last.up.up.obj.eq hx.1.up.up.up).and ((I.last.up.obj.eq hy.1.up.up.up).and
        (I.last.obj.eq hz.1.up.up.up)))))
    apply D.yes14 ht.up.up.up.weaken I.last.up.up.weaken I.last.up.weaken I.last.weaken
    rintro ⟨⟨⟨w,q⟩,n⟩,k⟩ ⟨hw,hq,hn,hk,a,b,c⟩
    have h := hw.1.1.1
    exact ⟨(hs w h).1,(hs w h).2,hq,hn,hk,(ord_mem.mp (a.symm ▸ hx.2 w h)).le,
      (ord_mem.mp (b.symm ▸ hy.2 w h)).le,(ord_mem.mp (c.symm ▸ hz.2 w h)).le⟩
  apply he.iff;intro w hw
  constructor
  · rintro ⟨q,_,n,_,k,_,⟨hq,hn,hk,a,b,c⟩,h⟩
    obtain ⟨u,v,z'⟩ := decode_query hq hn hk
    exact ⟨_,(congrArg ord u).trans a,(congrArg ord v).trans b,(congrArg ord z').trans c,h⟩
  · rintro ⟨a,hq,hn,hk,ha⟩
    have hl : t w/16 ≤ lim (C.s w) := by have := hs _ hw;unfold lim;omega
    exact ⟨_,(ord_mem.mp (hq.symm ▸ hx.2 w hw)).trans_le hl,
      _,(ord_mem.mp (hn.symm ▸ hy.2 w hw)).trans_le hl,
      _,(ord_mem.mp (hk.symm ▸ hz.2 w hw)).trans_le hl,
      ⟨Nat.succ_pos _,Nat.succ_pos _,Nat.succ_pos _,hq,hn,hk⟩,by change stage (t w) (query (Q a) (HFSplit.N a) (K a));rwa [query_decode]⟩

theorem D.eval14 {m} (p : BF m) {v : W → Fin m → ℕ} (ht : I C t)
    (hs : ∀ w, C.ok w → 64 ≤ t w ∧ t w < C.s w)
    (hv : ∀ i, Tiny C t fun w => v w i) :
    D C fun w => p.sat (fun _ => True) (stage (t w)) (v w) := by
  induction p generalizing W with
  | eq i j => exact (hv i).1.eq (hv j).1
  | mem i j => exact (hv j).1.bit (hv i).1
  | ask i j k => exact D.atom14 ht hs (hv i) (hv j) (hv k)
  | neg _ ih => exact (ih ht hs hv).not
  | conj _ _ ih jh => exact (ih ht hs hv).and (jh ht hs hv)
  | exIn j p ih =>
    have h : D C fun w => ∃ u < size (C.s w), B (v w j) u ∧
        p.sat (fun _ => True) (stage (t w)) (Fin.cons u (v w)) := by
      apply D.ex;apply D.guard ((hv j).1.up.bit T.new)
      apply ih ht.up.weaken (fun _ hw => hs _ hw.1.1)
      intro i;cases i using Fin.cases with
      | zero => exact ⟨T.new.weaken,fun _ hw => (mem_smaller hw.2).trans ((hv j).2 _ hw.1.1)⟩
      | succ i => simp only [Fin.cons_succ];exact (hv i).up.weaken
    apply h.iff;intro w hw;simp only [BF.sat,true_and]
    exact exists_congr fun u => and_iff_right_of_imp fun h' =>
      (mem_smaller h'.1).trans ((hv j).1.1 _ hw)
end
end HFSplit.FO
