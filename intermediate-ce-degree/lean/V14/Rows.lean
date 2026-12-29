module
public import Paper.Parity

@[expose] public section

/-!
# From one coded row to a family of plays (Lemmas 9 and 10)

First prove the rank bounds (`down`, `ord_mem`) for a member and an ordinal.
Read R[i] as the set of z for which tag(i,z) belongs to R. This determines
each entry even for a row containing irrelevant elements. `lemma9` supplies
all rows needed below.

A row will alternate left and right moves. Forget the side from which a move
was prescribed. With k moves still to play, `Seen W k` records a history
which extends to some row of W. The two directions of `family_iff` show why
this is sufficient to express a winning strategy. V14/Game.lean realizes
the family as an actual element of the finite universe.
-/

namespace V14Audit
open HFSplit Paper Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem down {a x y : ℕ} (hy : y < level (a+1)) (hx : y.testBit x = true) :
    x < level a := by
  by_contra! h
  rw [level_succ] at hy
  rw [Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) h))] at hx
  contradiction

theorem ord_mem {a n : ℕ} : ord n < level a ↔ n < a := by
  refine ⟨?_,ord_lt⟩
  induction n generalizing a with
  | zero => intro h;cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a => omega
  | succ n ih =>
    intro h
    cases a with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ a => exact Nat.succ_lt_succ (ih (down h ((bit_ord_succ n _).mpr (Or.inr rfl))))

/- Lemma 9. m = a+2. All indices are decoded, even for noncanonical R. -/
def read (a R i : ℕ) := pack (fun z => R.testBit (tag i z)) (level a)

theorem read_all {a R : ℕ} (hr : R < level (a+2)) (i z) :
    (read a R i).testBit z = R.testBit (tag i z) := by
  by_cases hz : z < level a
  · exact bit_pack hz _
  unfold read
  rw [Nat.testBit_lt_two_pow ((pack_lt (fun z => R.testBit (tag i z)) (level a)).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hz)))]
  symm;apply Bool.eq_false_iff.mpr;intro ht
  exact hz (down (down hr ht) ((bit_tag _ _ _).mpr (Or.inr (Or.inl rfl))))

/-- Lemma 9. At height a+2 a row can represent exactly the b-tuples of
elements of V_(a+1) when a ≥ 3 and b ≤ a. Use a = 2s−2 for iteration
and a = 2s−3 when the rows must themselves form an element of V_(2s). -/
theorem lemma9 {a b : ℕ} (ha : 3 ≤ a) (hb : b ≤ a) (u : Row b) :
    Fits a u ↔ ∃ R < level (a+2), ∀ i : Fin b, read a R i = u i := by
  constructor
  · intro hu
    refine ⟨rowCode a u,row_lt _ _,fun i => ?_⟩
    apply (read_correct ha hb hu i _).mp
    exact ⟨pack_lt _ _,fun z _ => read_all (row_lt a u) i z⟩
  · rintro ⟨R,_,h⟩ i
    rw [← h i];exact pack_lt _ _

/- Lemma 10. Each history is a pair of lists with the latest move first.
   Dropping k future pairs leaves a prefix of length r-k. Side choices
   are never stored. W is a predicate on complete plays. -/
abbrev Plays := Env → Env → Prop
def Seen (W : Plays) (k : ℕ) (x y : Env) :=
  ∃ a b, W a b ∧ a.drop k = x ∧ b.drop k = y

/-- Each complete play is legal and atomic. At each realized prefix every
next move on either side occurs in some row with that prefix. -/
def Family (N M r : ℕ) (W : Plays) :=
  (∃ x y, W x y) ∧
  (∀ x y, W x y → Game.Valid N M r 0 x y ∧ Atomic r x y) ∧
  ∀ k < r, ∀ x y, Seen W (k+1) x y →
    (∀ u < N, ∃ v < M, Seen W k (u::x) (v::y)) ∧
    (∀ v < M, ∃ u < N, Seen W k (u::x) (v::y))

section
variable {N M r k : ℕ} {x y : Env} {W : Plays}

/-- From a family to matching codes. The prefix is an invariant.
Choose a least reply extending it and use induction for the remaining rounds. -/
theorem family_sound (hw : Family N M r W)
    (hv : Game.Valid N M r k x y) (hs : Seen W k x y) :
    code N k x = code M k y := by
  induction k generalizing x y with
  | zero =>
    obtain ⟨a,b,h,rfl,rfl⟩ := hs
    exact (code_zero hv.left hv.right).mpr (hw.2.1 _ _ h).2
  | succ k ih =>
    have h := hw.2.2 k (by have := hv.left;omega) x y hs
    apply (code_step (Nat.add_right_cancel (hv.left.trans hv.right.symm))).mpr
    constructor
    · intro u hu
      have ex := h.1 u hu
      obtain ⟨hv',hs'⟩ := Nat.find_spec ex
      exact ⟨_,hv',ih (hv.extend hu hv') hs'⟩
    · intro v hv'
      have ex := h.2 v hv'
      obtain ⟨hu,hs'⟩ := Nat.find_spec ex
      exact ⟨_,hu,ih (hv.extend hu hv') hs'⟩

/-- Fix a strategy by taking the least reply preserving the remaining
    type. The disjunction forgets which side Spoiler chose at this move. -/
def chosenReply (N M k : ℕ) (x y : Env) :=
  (∀ v < M, code N k x = code M k (v::y.tail) → y.headD 0 ≤ v) ∨
  (∀ u < N, code N k (u::x.tail) = code M k y → x.headD 0 ≤ u)

def Good (N M r k : ℕ) (x y : Env) :=
  Game.Valid N M r k x y ∧ ∀ l, k+l ≤ r →
    code N (k+l) (x.drop l) = code M (k+l) (y.drop l) ∧
    (k+l < r → chosenReply N M (k+l) (x.drop l) (y.drop l))

theorem Good.now (h : Good N M r k x y) : code N k x = code M k y := by
  simpa using (h.2 0 (by have := h.1.left;omega)).1

theorem Good.step {u v} (h : Good N M r (k+1) x y) (hu : u < N) (hv : v < M)
    (he : code N k (u::x) = code M k (v::y)) (hc : chosenReply N M k (u::x) (v::y)) : Good N M r k (u::x) (v::y) := by
  refine ⟨h.1.extend hu hv,?_⟩
  rintro (_|l) hl
  · exact ⟨he,fun _ => hc⟩
  · rw [List.drop_succ_cons,List.drop_succ_cons,show k+(l+1) = k+1+l by omega]
    exact h.2 l (by omega)

theorem Good.responses (h : Good N M r (k+1) x y) :
    (∀ u < N, ∃ v < M, Good N M r k (u::x) (v::y)) ∧
    (∀ v < M, ∃ u < N, Good N M r k (u::x) (v::y)) := by
  have len := Nat.add_right_cancel (h.1.left.trans h.1.right.symm)
  have step := (code_step len).mp h.now
  constructor
  · intro u hu
    have ex := step.1 u hu
    obtain ⟨hv,he⟩ := Nat.find_spec ex
    exact ⟨_,hv,h.step hu hv he (.inl fun _ hv' he' => Nat.find_min' ex ⟨hv',he'⟩)⟩
  · intro v hv
    have ex := step.2 v hv
    obtain ⟨hu,he⟩ := Nat.find_spec ex
    exact ⟨_,hu,h.step hu hv he (.inr fun _ hu' he' => Nat.find_min' ex ⟨hu',he'⟩)⟩

/-- Continue a good history to a complete play. Nonemptiness of the left
domain lets us repeatedly choose its point zero and a matching reply. -/
theorem complete (hn : 0 < N) (h : Good N M r k x y) :
    Seen (Good N M r 0) k x y := by
  induction k generalizing x y with
  | zero => exact ⟨x,y,h,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨v,_,hv⟩ := h.responses.1 0 hn
    obtain ⟨a,b,hw,hx,hy⟩ := ih hv
    exact ⟨a,b,hw,by rw [← List.drop_drop,hx];rfl,by rw [← List.drop_drop,hy];rfl⟩

theorem seen_good (hs : Seen (Good N M r 0) k x y) (hk : k ≤ r) : Good N M r k x y := by
  obtain ⟨a,b,h,rfl,rfl⟩ := hs
  have la := h.1.left
  have lb := h.1.right
  refine ⟨⟨by rw [List.length_drop];omega,by rw [List.length_drop];omega,
    fun _ hx => h.1.xs _ (List.mem_of_mem_drop hx),
    fun _ hy => h.1.ys _ (List.mem_of_mem_drop hy)⟩,?_⟩
  intro l hl
  rw [List.drop_drop,List.drop_drop]
  simpa using h.2 (k+l) (by omega)

/-- The semantic core of Lemma 10. In the reverse direction collect all
complete Good histories. Each prefix admits a consistent choice of sides,
because the two alternatives in chosenReply refer only to that prefix. -/
theorem family_iff (hn : 0 < N) :
    (∃ W, Family N M r W) ↔ code N r [] = code M r [] := by
  have hv : Game.Valid N M r r [] [] := by constructor <;> simp
  constructor
  · rintro ⟨W,hw⟩
    obtain ⟨a,b,h⟩ := hw.1
    have hv' := (hw.2.1 a b h).1
    exact family_sound hw hv ⟨a,b,h,List.drop_eq_nil_of_le hv'.left.le,
      List.drop_eq_nil_of_le hv'.right.le⟩
  · intro he
    have h : Good N M r r [] [] := ⟨hv,fun l hl => by
      have : l = 0 := by omega
      subst l;exact ⟨he,by omega⟩⟩
    obtain ⟨a,b,hw,_,_⟩ := complete hn h
    refine ⟨Good N M r 0,⟨a,b,hw⟩,fun x y hu => ⟨hu.1,
      (code_zero hu.1.left hu.1.right).mp hu.now⟩,?_⟩
    intro k hk x y hs
    have hg := seen_good hs hk
    constructor
    · intro u hu
      obtain ⟨v,hv',he'⟩ := hg.responses.1 u hu
      exact ⟨v,hv',complete hn he'⟩
    · intro v hv'
      obtain ⟨u,hu,he'⟩ := hg.responses.2 v hv'
      exact ⟨u,hu,complete hn he'⟩

theorem lemma10 {i j r} (hi : 0 < i) :
    (∃ W, Family (size i) (size j) r W) ↔ Same r i j :=
  (family_iff (size_pos hi)).trans (typ_iff hi)

end


end
end V14Audit
