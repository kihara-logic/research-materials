module

public import HFSplit.Theories

@[expose] public section

/-!
# Two combinatorial arguments for the upper bound

`Lemma67.lastBy` chooses the earliest p by which all current types have
appeared. Its type is new at p. `windowAnswer` takes a separating cut z
and equality of the depth-d type sets. For odd d, either 2q+1 ≤ d and restriction
applies, or 2q ≥ d+1 and the separator rules out later representatives.
A pair (d,d+1) would escape both arguments.

For Proposition 8, `Paper.d` is the least odd depth ≥ e+c. A drop costs
one new type, giving `g` = cap d − 1 and `limit` = 2g+1 changes. Count
transitions at j < t. Once a finite maximum w of the count is attained,
the questions “has the count exceeded j?” give precisely w yes answers.
`parity` computes the entire list in advance, and `below` derives
incompleteness by monotonicity and strictness of the jump.
-/

namespace Lemma67
open HFSplit
noncomputable section

/-- First appearance of the last type seen by a finite endpoint u. -/
theorem lastBy {d a u} (hu : 0 < u) (ha : types d a = types d u) :
    ∃ p, 0 < p ∧ p ≤ a ∧ types d p = types d u ∧
      ∀ i, 0 < i → typ d p = typ d i → p ≤ i := by
  classical
  have ex : ∃ p, types d p = types d u := ⟨a,ha⟩
  let p := Nat.find ex
  have hp : types d p = types d u := Nat.find_spec ex
  have pos : 0 < p := by
    have hm : typ d u ∈ types d p := hp.symm ▸ mem_types.mpr ⟨u,hu,le_rfl,rfl⟩
    obtain ⟨j,hj,hjp,_⟩ := mem_types.mp hm
    omega
  refine ⟨p,pos,Nat.find_min' ex ha,hp,?_⟩
  intro i hi he
  by_contra! hlt
  apply Nat.find_min ex (show p-1 < p by omega)
  rw [← hp]
  apply Finset.Subset.antisymm (types_mono d (by omega))
  intro v hv
  obtain ⟨j,hj,hjp,rfl⟩ := mem_types.mp hv
  rcases hjp.eq_or_lt with rfl|h
  · exact mem_types.mpr ⟨i,hi,by omega,he.symm⟩
  · exact mem_types.mpr ⟨j,hj,by omega,rfl⟩

theorem windowAnswer {d z w x} (hd : ∃ l, d = 2*l+1) (hzw : z ≤ w)
    (hs : types d z = types d w) (hc : Separates d z) (hx : N x ≤ z) :
    stage z x ↔ stage w x := by
  refine ⟨stage_mono hzw,fun h => le_trans h (Finset.card_le_card ?_)⟩
  -- The return implication is the difficult one when a query was negative.
  -- Low case. Restrict d-types to depth 2q+1, then filter by the 2q-type.
  by_cases hq : 2*Q x+1 ≤ d
  · exact (low hzw hs hq _).symm.subset
  -- High case. Oddness gives d+1 ≤ 2q. No later position can share
  -- the 2q-type of N x, since N x ≤ z and the cut is visible at depth d+1.
  obtain ⟨l,hl⟩ := hd
  have hn : 0 < N x := Nat.succ_pos _
  rw [V14Comparison.high_final hc (by omega : d+1 ≤ 2*Q x) hn hx]
  exact fun c h => V14Comparison.mem_final.mpr ⟨w,h⟩

end
end Lemma67
namespace Paper
open HFSplit Classical Primrec
noncomputable section
set_option maxHeartbeats 2000000
def d (c e : ℕ) := 2*((e+c)/2)+1
theorem least_odd (c e) : 0 < d c e ∧ e+c ≤ d c e ∧ (∃ l, d c e = 2*l+1) ∧
    ∀ l, e+c ≤ 2*l+1 → d c e ≤ 2*l+1 := by
  unfold d; exact ⟨by omega,by omega,⟨_,rfl⟩,by intros;omega⟩
theorem prD (c) : Primrec (d c) :=
  succ.comp (nat_mul.comp (const 2) (nat_div.comp (nat_add.comp .id (const c)) (const 2)))

def count (P : ℕ → Prop) : ℕ → ℕ := Nat.rec 0 fun s n => n + if P s then 1 else 0
theorem count_succ (P s) : count P (s+1) = count P s + if P s then 1 else 0 := rfl
theorem countMono (P) : Monotone (count P) :=
  monotone_nat_of_le_succ fun s => by rw [count_succ];omega

theorem final_count {P b} (hb : ∀ s, count P s ≤ b) :
    ∃ z, ∀ s ≥ z, count P s = count P z ∧ ¬P s := by
  let R := (Finset.range (b+1)).filter fun k => ∃ s, count P s = k
  have mem (s) : count P s ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hb s)),s,rfl⟩
  obtain ⟨k,hk,hmax⟩ := R.exists_max_image id ⟨_,mem 0⟩
  obtain ⟨z,rfl⟩ := (Finset.mem_filter.mp hk).2
  refine ⟨z,fun s hs => ⟨le_antisymm (hmax _ (mem s)) (countMono P hs),?_⟩⟩
  intro hp
  have h : count P (s+1) ≤ count P z := hmax _ (mem (s+1))
  rw [count_succ,ite_eq_left hp] at h
  have := countMono P hs;omega

def g (c e) := cap (d c e) - 1
def limit (c e) := 2*g c e + 1

theorem prLimit (c) : Primrec (limit c) :=
  succ.comp (nat_mul.comp (const 2) (nat_sub.comp (prCap.comp (prD c)) (const 1)))

theorem prCount {P : ℕ → ℕ → Prop} (h : PrimrecRel P) :
    Primrec₂ (fun e => count (P e)) :=
  nat_rec (g := fun e p => p.2 + if P e p.1 then 1 else 0) (const 0)
    (nat_add.comp₂ (snd.comp₂ .right)
      (Primrec.ite (h.comp fst (fst.comp snd)) (const 1) (const 0)))

/-- The output rule of Proposition 8, on every possible reply vector. -/
def affirmative (l : List Bool) := (l.filter id).length

theorem prAffirmative : Primrec affirmative := by
  have p : PrimrecRel (fun b : Bool => fun _ : ℕ => b = true) :=
    Primrec.eq.comp fst (const true)
  apply (list_length.comp ((PrimrecRel.listFilter p).comp .id (const 0))).of_eq
  intro l
  simp [affirmative,show (fun b : Bool => b) = id from rfl]

theorem affirmative_eq {l : List Bool} {w : ℕ} (hw : w ≤ l.length)
    (h : ∀ i, ∀ hi : i < l.length, l[i] = true ↔ i < w) :
    affirmative l = w := by
  have hl : l = List.replicate w true ++ List.replicate (l.length-w) false := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      rw [List.getElem_append]
      split
      · rename_i a;rw [List.getElem_replicate];exact (h i hi).mpr (by simpa using a)
      · rename_i a;rw [List.getElem_replicate];exact Bool.eq_false_iff.mpr
          ((h i hi).not.mpr (by simpa using a))
  conv => lhs; rw [hl]
  simp [affirmative]

/-- Ask whether each threshold was reached. Return the parity of the
    number of affirmative replies, including for non-monotone reply vectors. -/
theorem parity {A : Oracle} {score : ℕ × ℕ → ℕ} {L : ℕ → ℕ}
    (hp : Primrec score) (hl : Primrec L)
    (hm : ∀ e, ∃ w, w ≤ L e ∧ (∀ t, score (e,t) ≤ w) ∧
      (∃ t, score (e,t) = w) ∧ (w%2 = 1 ↔ A e)) :
    TruthTable A Halt := by
  have h : PrimrecRel fun p : ℕ × ℕ => fun t => p.2 < score (p.1,t) :=
    nat_lt.comp (snd.comp fst) (hp.comp (Primrec.pair (fst.comp fst) snd))
  obtain ⟨f,hf,hq⟩ := re_to_halt (reExists h)
  let qs (e : ℕ) := (List.range (L e)).map fun j => f (e,j)
  let out (p : ℕ × List Bool) := decide (affirmative p.2 % 2 = 1)
  have pq : Primrec qs := list_map (list_range.comp hl) (hf.comp₂ Primrec₂.pair)
  have po : Primrec out :=
    (Primrec.eq.comp (nat_mod.comp (prAffirmative.comp snd)
      (const 2)) (const 1)).decide
  refine ⟨qs,out,pq,po,?_⟩
  intro e
  obtain ⟨w,hw,hb,⟨s,hs⟩,ha⟩ := hm e
  let l := (qs e).map (bit Halt)
  have len : l.length = L e := by simp [l,qs]
  have hget (i : ℕ) (hi : i < l.length) : l[i] = true ↔ i < w := by
    simp only [l,qs,List.getElem_map,List.getElem_range,bit,decide_eq_true_eq,hq]
    exact ⟨by rintro ⟨t,ht⟩; exact lt_of_lt_of_le ht (hb t),
      fun hi' => ⟨s,hi'.trans_eq hs.symm⟩⟩
  have he := affirmative_eq (l := l) (w := w) (by omega) hget
  change decide (affirmative l % 2 = 1) = _
  rw [he]
  exact decide_eq_decide.mpr ha

theorem strictJump (A : Oracle) : ¬ Turing (Jump A) A := by
  have tt : TruthTable (Jump A) (Jump A) := by
    refine ⟨fun x => [x], fun p => p.2.getD 0 false,
      list_cons.comp .id (const []),(list_getD false).comp snd (const 0),fun _ => rfl⟩
  exact incomplete tt

theorem tt_le {A B : Oracle} (ht : TruthTable A B) : Turing A B := by
  obtain ⟨q,f,hq,hf,h⟩ := ht
  let ok (p : ℕ × List Bool) := ∀ i ∈ q p.1, i < p.2.length
  let F (p : ℕ × List Bool) := f (p.1,(q p.1).map (fun i => p.2.getD i false))
  have pf : Primrec F := hf.comp (Primrec.pair fst (list_map (hq.comp fst)
    ((list_getD false).comp₂ (snd.comp₂ .left) .right)))
  have po : PrimrecPred ok := by
    have rel : PrimrecRel (fun i n : ℕ => ¬i < n) := nat_lt.not
    exact (rel.exists_mem_list.comp (hq.comp fst) (list_length.comp snd)).not.of_eq
      fun _ => by simp [ok]
  have key (e n) (h0 : ok (e,initial B n)) : F (e,initial B n) = bit A e := by
    refine Eq.trans (congrArg (fun l => f (e,l)) (List.map_congr_left ?_)) (h e)
    intro i hi
    have hh : i < n := by simpa [initial] using h0 i hi
    simp [initial,List.getD_eq_getElem?_getD,List.getElem?_range hh]
  refine ⟨fun p => if ok p then some (F p) else none,
    Primrec.ite po (option_some.comp pf) (const none),?_,?_⟩
  · intro e n b h0
    dsimp only at h0; split at h0
    · exact (Option.some.inj h0).symm.trans (key e n ‹_›)
    · contradiction
  · intro e
    refine ⟨(q e).toFinset.sup id + 1,fun n hn => ?_⟩
    have hn' : ok (e,initial B n) := by
      intro i hi
      have hle : i ≤ (q e).toFinset.sup id := Finset.le_sup (f := id) (List.mem_toFinset.mpr hi)
      simp [initial];omega
    dsimp only; rw [ite_eq_left hn',key _ _ hn']

theorem jumpMono {A B : Oracle} (h : Turing A B) : Turing (Jump A) (Jump B) := by
  obtain ⟨f,hf,he⟩ := jump_reIn A
  have hr : REIn (Jump A) B := ⟨f,hf.trans (turing_iff.mp h),he⟩
  obtain ⟨r,pr,h⟩ := jump_complete hr
  exact tt_le ⟨fun x => [r x], fun p => p.2.getD 0 false,
    list_cons.comp pr (const []),(list_getD false).comp snd (const 0),
    fun x => show bit (Jump B) (r x) = bit (Jump A) x from decide_eq_decide.mpr (h x)⟩

theorem below (ht : TruthTable (Jump Split) Halt) : ¬ Turing Halt Split := by
  intro h
  have h₁ : Turing (Jump Halt) (Jump Split) := jumpMono h
  have h₂ : Turing (Jump Split) Halt := tt_le ht
  exact strictJump Halt (turing_iff.mpr ((turing_iff.mp h₁).trans (turing_iff.mp h₂)))

end
end Paper
