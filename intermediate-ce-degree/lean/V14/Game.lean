module

public import V14.Iter

@[expose] public section

/-!
# Coding the family in Lemma 10

Row R records the h-th pair at 2h and 2h+1. `moves` reverses each list
so that dropping r−h pairs recovers the first h rounds. `LegalPlay` checks
the domains and preservation and reflection of equality and membership.
`Respond` quantifies over all possible moves on one side after a fixed prefix.
Requiring it for both sides gives exactly the two projection equalities.

`plays_iff` compares these row conditions with `Family`. For `match14_iff`
pick one code per complete play. The 2r entries are elements of V_(2s−2),
each row fits in V_(2s−1), and the set of chosen rows fits in V_(2s).
This uses the two power sets between consecutive positions.
-/
namespace HFSplit.FO
open V14Audit Classical
noncomputable section
set_option maxHeartbeats 1800000
def moves (s R r a : ℕ) : Env :=
  (List.range r).map fun u => get s R (2*(r-1-u)+a)
theorem moves_len (s R r a) : (moves s R r a).length = r := by simp [moves]
theorem moves_at {s R r a h : ℕ} (hh : h < r) :
    (moves s R r a).getD (r-1-h) 0 = get s R (2*h+a) := by
  have he : r-1-h < r := by omega
  simp [moves,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range he,
    show r-1-(r-1-h) = h by omega]
theorem prefix_iff {x y : Env} {r h} (hx : x.length = r) (hy : y.length = r) (hh : h ≤ r) :
    x.drop (r-h) = y.drop (r-h) ↔ ∀ i < h, x.getD (r-1-i) 0 = y.getD (r-1-i) 0 := by
  have aux (i) (hi : i < h) :
      (x.drop (r-h)).getD i 0 = (y.drop (r-h)).getD i 0 ↔
      x.getD (r-h+i) 0 = y.getD (r-h+i) 0 := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
  constructor
  · intro he i hi
    have hb : h-1-i < h := by omega
    have := (aux _ hb).mp (by rw [he])
    rwa [show r-h+(h-1-i) = r-1-i by omega] at this
  · intro he; apply List.ext_getElem
    · simp [hx,hy]
    intro i hi hj
    have hi' : i < h := by rw [List.length_drop,hx] at hi;omega
    have := (aux _ hi').mpr (by rw [show r-h+i = r-1-(h-1-i) by omega];apply he;omega)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using this

def prefixEq (s R Q h : ℕ) :=
  ∀ i < h, get s R (2*i) = get s Q (2*i) ∧ get s R (2*i+1) = get s Q (2*i+1)
theorem pref {s R Q r h} (hh : h ≤ r) :
    prefixEq s R Q h ↔
    (moves s R r 0).drop (r-h) = (moves s Q r 0).drop (r-h) ∧
    (moves s R r 1).drop (r-h) = (moves s Q r 1).drop (r-h) := by
  rw [prefix_iff (moves_len ..) (moves_len ..) hh,prefix_iff (moves_len ..) (moves_len ..) hh]
  unfold prefixEq
  simp only [← forall_and]
  apply forall_congr';intro i;apply forall_congr';intro hi
  simp only [moves_at (hi.trans_le hh),Nat.add_zero]

theorem drop_step {s R r h a} (hh : h < r) :
    (moves s R r a).drop (r-1-h) = get s R (2*h+a) :: (moves s R r a).drop (r-h) := by
  have he : r-1-h < (moves s R r a).length := by rw [moves_len];omega
  rw [← moves_at hh,List.drop_eq_getElem_cons he,show r-1-h+1 = r-h by omega]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he,Option.getD_some]

def LegalPlay (s R r i j : ℕ) :=
  (∀ h < r, get s R (2*h) < size i ∧ get s R (2*h+1) < size j) ∧
  ∀ h < r, ∀ k < r,
   (get s R (2*h) = get s R (2*k) ↔ get s R (2*h+1) = get s R (2*k+1)) ∧
   (B (get s R (2*k)) (get s R (2*h)) ↔ B (get s R (2*k+1)) (get s R (2*h+1)))

theorem allMoves {s R r a N} : (∀ u ∈ moves s R r a, u < N) ↔
    ∀ h < r, get s R (2*h+a) < N := by
  constructor
  · intro hh h hi; rw [← moves_at hi]
    have he : r-1-h < (moves s R r a).length := by rw [moves_len];omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem he,Option.getD_some]
    exact hh _ (List.getElem_mem he)
  · intro hh u hu
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
    exact hh _ (by have := List.mem_range.mp hl;omega)

theorem play_iff (s R r i j) :
    LegalPlay s R r i j ↔ Game.Valid (size i) (size j) r 0 (moves s R r 0) (moves s R r 1)
       ∧ Atomic r (moves s R r 0) (moves s R r 1) := by
  constructor
  · rintro ⟨h,p⟩
    refine ⟨⟨moves_len ..,moves_len ..,allMoves.mpr fun u hu => (h u hu).1,
      allMoves.mpr fun u hu => (h u hu).2⟩,?_⟩
    intro a b
    have aux (u : Fin r) (d) : (moves s R r d).getD u 0 = get s R (2*(r-1-u)+d) := by
      rw [← moves_at (by omega : r-1-u.val < r),show r-1-(r-1-u.val) = u.val by omega]
    simp only [aux,Nat.add_zero]
    have hh := p (r-1-a) (by omega) (r-1-b) (by omega)
    exact ⟨hh.1,Bool.eq_iff_iff.mpr hh.2⟩
  · rintro ⟨h,p⟩
    refine ⟨fun u hu => ⟨allMoves.mp h.xs u hu,allMoves.mp h.ys u hu⟩,?_⟩
    intro a ha b hb
    have hh := p ⟨r-1-a,by omega⟩ ⟨r-1-b,by omega⟩
    simp only [moves_at ha,moves_at hb,Nat.add_zero] at hh
    exact ⟨hh.1,Bool.eq_iff_iff.mp hh.2⟩

def Respond (s W R h a u : ℕ) :=
  ∃ Q < size s, B W Q ∧ prefixEq s R Q h ∧ get s Q (2*h+a) = u
def Plays14 (s W r i j : ℕ) :=
  (∃ R < size s, B W R) ∧
  ∀ R < size s, B W R → LegalPlay s R r i j ∧
    ∀ h < r, (∀ u < size i, Respond s W R h 0 u) ∧ (∀ u < size j, Respond s W R h 1 u)

def represented (s W r : ℕ) : Plays := fun x y =>
  ∃ R < size s, B W R ∧ moves s R r 0 = x ∧ moves s R r 1 = y

theorem plays_iff {s W r i j} : Plays14 s W r i j ↔
    Family (size i) (size j) r (represented s W r) := by
  constructor
  · rintro ⟨⟨R,hr,hR⟩,H⟩
    refine ⟨⟨_,_,_,hr,hR,rfl,rfl⟩,?_,?_⟩
    · rintro _ _ ⟨p,hp,hb,rfl,rfl⟩;exact (play_iff ..).mp (H p hp hb).1
    rintro k hk _ _ ⟨_,_,⟨p,hp,hb,rfl,rfl⟩,rfl,rfl⟩
    let h := r-1-k
    have hl : h < r := by unfold h;omega
    have he : r-h = k+1 := by unfold h;omega
    have he' : r-1-h = k := by unfold h;omega
    have aux (q) (hq : q < size s) (ht : B W q) (hpre : prefixEq s p q h) :
        Seen (represented s W r) k
          (get s q (2*h) :: (moves s p r 0).drop (k+1))
          (get s q (2*h+1) :: (moves s p r 1).drop (k+1)) := by
      obtain ⟨h1,h2⟩ := (pref hl.le).mp hpre
      rw [he] at h1 h2
      refine ⟨_,_,⟨q,hq,ht,rfl,rfl⟩,?_,?_⟩
      · rw [h1,← he',drop_step hl,he,he',Nat.add_zero]
      · rw [h2,← he',drop_step hl,he,he']
    have hh := (H p hp hb).2 h hl
    constructor
    · intro u hu
      obtain ⟨q,hq,ht,hpre,rfl⟩ := hh.1 u hu
      exact ⟨_,((H q hq ht).1.1 h hl).2,aux q hq ht hpre⟩
    · intro u hu
      obtain ⟨q,hq,ht,hpre,rfl⟩ := hh.2 u hu
      exact ⟨_,((H q hq ht).1.1 h hl).1,aux q hq ht hpre⟩
  · rintro ⟨⟨_,_,⟨R,hr,hR,_,_⟩⟩,hv,H⟩
    refine ⟨⟨R,hr,hR⟩,fun p hp hb => ⟨(play_iff ..).mpr (hv _ _ ⟨p,hp,hb,rfl,rfl⟩),?_⟩⟩
    intro h hl
    have hh := H (r-1-h) (by omega) _ _ ⟨_,_,⟨p,hp,hb,rfl,rfl⟩,rfl,rfl⟩
    rw [show r-1-h+1 = r-h by omega] at hh
    have aux (u v) (hu : Seen (represented s W r) (r-1-h)
        (u :: (moves s p r 0).drop (r-h)) (v :: (moves s p r 1).drop (r-h))) :
        Respond s W p h 0 u ∧ Respond s W p h 1 v := by
      obtain ⟨_,_,⟨q,hq,ht,rfl,rfl⟩,ha,hb'⟩ := hu
      rw [drop_step hl,List.cons.injEq] at ha hb'
      have hx := (pref hl.le).mpr ⟨ha.2.symm,hb'.2.symm⟩
      exact ⟨⟨q,hq,ht,hx,ha.1⟩,⟨q,hq,ht,hx,hb'.1⟩⟩
    exact ⟨fun u hu => by obtain ⟨v,_,h'⟩ := hh.1 u hu;exact (aux _ _ h').1,
      fun v hv' => by obtain ⟨u,_,h'⟩ := hh.2 v hv';exact (aux _ _ h').2⟩

theorem encodeMoves {s r i j x y} (hs : 33 ≤ s) (hr : r ≤ s/4) (hi : i < s) (hj : j < s)
    (h : Game.Valid (size i) (size j) r 0 x y) :
    ∃ R < level (base s+2), moves s R r 0 = x ∧ moves s R r 1 = y := by
  let f : Row (2*r) := fun k =>
    if k.val % 2 = 0 then x.getD (r-1-k.val/2) 0 else y.getD (r-1-k.val/2) 0
  have hn : size i ≤ level (base s+1) := by rw [(rankEq hs).1];exact small_le hi
  have hm : size j ≤ level (base s+1) := by rw [(rankEq hs).1];exact small_le hj
  have hf : Fits (base s) f := by
    intro k;unfold f;split
    · exact list_get_lt h.xs hn _
    · exact list_get_lt h.ys hm _
  obtain ⟨R,hR,he⟩ := (lemma9 (by unfold base;omega : 3 ≤ base s)
    (by unfold base;omega : 2*r ≤ base s) f).mp hf
  have hR' : R < size s := hR.trans_le (level_strict.monotone (by unfold base;omega : base s+2 ≤ 2*s))
  have hg (k : Fin (2*r)) : get s R k = f k := by
    rw [← he k];apply Nat.eq_of_testBit_eq;intro a;rw [get_bit hs hR',read_all hR]
  refine ⟨R,hR,?_,?_⟩
  · have hh := (prefix_iff (moves_len s R r 0) (show x.length = r from h.left) le_rfl)
    rw [Nat.sub_self,List.drop_zero,List.drop_zero] at hh
    apply hh.mpr;intro a ha;rw [moves_at ha,hg ⟨2*a+0,by omega⟩]
    simp [f]
  · have hh := (prefix_iff (moves_len s R r 1) (show y.length = r from h.right) le_rfl)
    rw [Nat.sub_self,List.drop_zero,List.drop_zero] at hh
    apply hh.mpr;intro a ha;rw [moves_at ha,hg ⟨2*a+1,by omega⟩]
    simp [f,show (2*a+1)/2 = a by omega,show (2*a+1)%2 = 1 by omega]

def Match14 (s r i j : ℕ) := ∃ W < size s, Plays14 s W r i j
theorem match14_iff {s r i j} (hs : 33 ≤ s) (hr : r ≤ s/4) (hi : i < s) (hj : j < s)
    (hp : 0 < i) : Match14 s r i j ↔ typ r i = typ r j := by
  rw [← show (∃ W, Family (size i) (size j) r W) ↔ typ r i = typ r j from family_iff (size_pos hp)]
  constructor
  · rintro ⟨W,_,hw⟩;exact ⟨_,plays_iff.mp hw⟩
  · rintro ⟨w,hw⟩
    -- Select a single row per completed play before forming the family.
    choose row hrow using fun x y (h : w x y) => encodeMoves hs hr hi hj (hw.2.1 x y h).1
    let p (R : ℕ) := decide (∃ x y, ∃ h : w x y, row x y h = R)
    let W := pack p (level (base s+2))
    have hW : W < size s := by
      have hh : W < level (base s+3) := pack_lt _ _
      rwa [(rankEq hs).2] at hh
    refine ⟨W,hW,plays_iff.mpr ?_⟩
    suffices represented s W r = w by rwa [this]
    funext x y;apply propext
    constructor
    · rintro ⟨R,_,hb,rfl,rfl⟩
      have hR : R < level (base s+2) := down (a := base s+2)
        (by rw [(rankEq hs).2];exact hW) hb
      obtain ⟨x,y,h,rfl⟩ := of_decide_eq_true ((bit_pack hR p).symm.trans hb)
      rw [(hrow x y h).2.1,(hrow x y h).2.2]
      exact h
    · intro h
      obtain ⟨hR,hx,hy⟩ := hrow x y h
      refine ⟨row x y h,hR.trans_le (level_strict.monotone (by unfold base;omega : base s+2 ≤ 2*s)),?_,hx,hy⟩
      rw [B,show W = _ from rfl,bit_pack hR]
      exact decide_eq_true ⟨x,y,h,rfl⟩
end
end HFSplit.FO
