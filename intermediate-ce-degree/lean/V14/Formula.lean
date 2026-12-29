module

public import V14.Game

@[expose] public section

/-!
# One formula for games of varying length (Lemma 10)

`D.match14` expresses that there exists a nonempty family of legal rows
closed under both kinds of response. All tests quantify over rows, moves
and positions, so the formula is independent of the number of rounds.
The bound r ≤ ⌊s/4⌋ ensures that indices 2h,2h+1 fit. `lemma10_formula`
in Core.lean specializes the construction to ordinal inputs.

`D.earlier14` expresses U = V_(2j). Include j ≥ 1 separately when using
Earlier(U,j). `D.before` uses existence of this object to impose j < s.
`I.floor14` checks t = 16H+c by a disjunction over c < 16, with the
multiplication realized by iterating sixteen successor steps.
-/
namespace HFSplit.FO
open Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {W : Type} {C : Ctx W} {x y i j r a u : W → ℕ}
def Short (C : Ctx W) (x : W → ℕ) := I C x ∧ ∀ w, C.ok w → x w ≤ C.s w/4
theorem Short.up {U} {p : W → U → Prop} {f} (h : Short C x) :
    Short (C.push p f) fun w => x w.1 := ⟨h.1.up,fun _ hw => h.2 _ hw.1⟩
theorem Short.weaken {P} (h : Short C x) : Short (C.assume P) x :=
  ⟨h.1.weaken,fun _ hw => h.2 _ hw.1⟩
theorem Short.index (h : Short C x) :
    Short (C.num.assume fun w => w.2 < x w.1) Prod.snd :=
  ⟨I.last.weaken,fun _ hw => hw.2.le.trans (h.2 _ hw.1.1)⟩
theorem Short.even (h : Short C x) : I C fun w => 2*x w :=
  I.scale14 2 h.1 (fun w hw => by have := h.2 _ hw;have := big _ hw;unfold lim;omega)
theorem Short.odd (h : Short C x) : I C fun w => 2*x w+1 :=
  h.even.inc14 (fun _ hw => by have := h.2 _ hw;have := big _ hw;unfold lim;omega)

theorem D.pref14 (hx : T C x) (hy : T C y) (ha : Short C a) :
    D C fun w => prefixEq (C.s w) (x w) (y w) (a w) := by
  unfold prefixEq
  apply D.al ha.1
  exact ((hx.up.weaken.get ha.index.even.1).eq (hy.up.weaken.get ha.index.even.1)).and
    ((hx.up.weaken.get ha.index.odd.1).eq (hy.up.weaken.get ha.index.odd.1))

theorem D.atomic14 (hx : T C x) (ha : Short C a) (hr : Short C r) :
    D C fun w =>
     (get (C.s w) (x w) (2*a w) = get (C.s w) (x w) (2*r w) ↔
      get (C.s w) (x w) (2*a w+1) = get (C.s w) (x w) (2*r w+1)) ∧
     (B (get (C.s w) (x w) (2*r w)) (get (C.s w) (x w) (2*a w)) ↔
      B (get (C.s w) (x w) (2*r w+1)) (get (C.s w) (x w) (2*a w+1))) := by
  have p := hx.get ha.even.1
  have q := hx.get ha.odd.1
  have v := hx.get hr.even.1
  have u' := hx.get hr.odd.1
  exact ((p.eq v).both (q.eq u')).and ((v.bit p).both (u'.bit q))

theorem D.legal14 (hx : T C x) (hr : Short C r) (hi : T C fun w => domain (i w))
    (hj : T C fun w => domain (j w)) :
    D C fun w => LegalPlay (C.s w) (x w) (r w) (i w) (j w) := by
  unfold LegalPlay;apply D.and
  · apply D.al hr.1
    apply ((hi.up.weaken.bit (hx.up.weaken.get hr.index.even.1)).and
      (hj.up.weaken.bit (hx.up.weaken.get hr.index.odd.1))).iff
    intro w _;simp [B,domain,Nat.testBit_two_pow_sub_one,Ctx.push]
  · apply D.al hr.1;apply D.al hr.1.up.weaken
    exact D.atomic14 hx.up.weaken.up.weaken hr.index.up.weaken hr.up.weaken.index

theorem D.reply14 (hx : T C x) (hy : T C y) (ha : Short C a)
    (hi : T C fun w => domain (i w)) (d : ℕ) (hd : I C fun w => 2*a w+d) :
    D C fun w => ∀ v < size (i w), Respond (C.s w) (x w) (y w) (a w) d v := by
  have hh : D C fun w => ∀ v < size (C.s w), B (domain (i w)) v →
      Respond (C.s w) (x w) (y w) (a w) d v := by
    apply D.all;apply D.imp (hi.up.bit T.new)
    unfold Respond;apply D.ex;apply D.and (hx.up.up.bit T.new)
    exact (D.pref14 hy.up.up T.new ha.up.up).and ((T.new.get hd.1.up.up).eq T.new.up)
  apply hh.iff; intro w hw
  simp only [B,domain,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  have hle : size (i w) ≤ size (C.s w) := by
    have h := hi.1 _ hw
    change 2^size (i w)-1 < size (C.s w) at h
    have := Nat.lt_two_pow_self (n := size (i w))
    omega
  exact ⟨fun h v hv => h v (hv.trans_le hle) hv,fun h v _ => h v⟩

theorem D.match14 (hr : Short C r) (hi : I C i) (hj : I C j)
    (his : ∀ w, C.ok w → i w < C.s w) (hjs : ∀ w, C.ok w → j w < C.s w) :
    D C fun w => Match14 (C.s w) (r w) (i w) (j w) := by
  have h1 := T.past14 hi his
  have h2 := T.past14 hj hjs
  unfold Match14 Plays14
  apply D.ex;apply D.and
  · apply D.ex;exact T.new.up.bit T.new
  apply D.all;apply D.imp (T.new.up.bit T.new)
  apply D.and (D.legal14 T.new hr.up.up h1.up.up h2.up.up)
  apply D.al hr.1.up.up
  have hh : Short C.new.new (fun w => r w.1.1) := hr.up.up
  exact (D.reply14 T.new.up.up.weaken T.new.up.weaken hh.index h1.up.up.up.weaken 0
    hh.index.even).and (D.reply14 T.new.up.up.weaken T.new.up.weaken hh.index
      h2.up.up.up.weaken 1 hh.index.odd)

theorem D.earlier14 (hx : I C x) (hy : T C y) :
    D C fun w => y w = domain (x w) := by
  apply (D.iter14 (Defined.repD (F := Power) (fun a b => D.power a b) 2) hx hy).iff
  intro w hw
  have hm : Monotone dom := by
    intro i j hij;unfold dom
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (level_strict.monotone hij)) _
  apply iter14_iff (f := fun i => dom (2*i)) (by simp [dom,level_zero]) _ (big _ hw) (hx.2 _ hw)
  · intro he i hi
    have h := dom_lt.mp (show dom (2*x w) < level (2*C.s w) from he ▸ hy.1 w hw)
    exact dom_lt.mpr (by unfold lim;omega)
  · intro M i u ha hb;rw [Nat.mul_succ];exact rep_iff hm power_iff ha hb

theorem D.before (hx : I C x) : D C fun w => x w < C.s w := by
  have hh : D C fun w => ∃ U < size (C.s w), U = domain (x w) := by
    apply D.ex;exact D.earlier14 hx.up T.new
  apply hh.iff;intro w _
  simp only [exists_eq_right]
  change dom (2*x w) < level (2*C.s w) ↔ _
  rw [dom_lt];omega

theorem D.past14 {F : W → ℕ → Prop} (h : D C.early fun w => F w.1 w.2) :
    D C fun w => ∃ i < C.s w, F w i := by
  obtain ⟨f,hf⟩ := h
  have hh : D C.num fun w => w.2 < C.s w.1 ∧ F w.1 w.2 := by
    apply D.guard (D.before I.last)
    exact ⟨f,fun w hw => hf w ⟨hw.1.1,hw.2⟩⟩
  apply (D.en (F := fun w i => i < C.s w ∧ F w i) hh).iff
  intro w hw
  have := big w hw
  apply exists_congr
  intro i
  apply and_iff_right_of_imp
  intro hi
  unfold lim; omega

theorem D.allPast14 {F : W → ℕ → Prop} (h : D C.early fun w => F w.1 w.2) :
    D C fun w => ∀ i < C.s w, F w i :=
  (D.past14 (F := fun w i => ¬F w i) h.not).not.iff fun _ _ => by simp

theorem I.floor14 (hx : I C x) (hs : ∀ w, C.ok w → x w < C.s w) :
    I C fun w => x w/16 := by
  apply I.of_graph (F := fun w i => ∃ v < lim (C.s w),
    Iter14 (rep Step 16) (C.s w) i (ord v) ∧
    ∃ c : Fin 16, rep Step c.val (size (C.s w)) (ord v) (ord (x w)))
  · intro w hw;have := big _ hw;have := hs _ hw;unfold lim;omega
  · intro w hw i hi
    have hv (v) (h : v < lim (C.s w)) : ord v < size (C.s w) := ord_lt (h.trans_le (Nat.sub_le _ _))
    have he (v) (h : v < lim (C.s w)) :
        Iter14 (rep Step 16) (C.s w) i (ord v) ↔ v = 16*i := by
      refine Iff.trans ?_ ord_strict.injective.eq_iff
      apply iter14_iff (f := fun j => ord (16*j)) (by simp [ord]) _ (big _ hw) hi
      · intro eq j hj;have := ord_strict.injective eq;exact ord_lt (by omega)
      · intro M j u ha hb;rw [Nat.mul_succ];exact rep_iff ord_strict.monotone
          (fun hx hy => step_ord hy hx) ha hb
    have hr (v) (h : v < lim (C.s w)) (c : Fin 16) :
        rep Step c.val (size (C.s w)) (ord v) (ord (x w)) ↔ x w = v+c.val :=
      (rep_iff ord_strict.monotone (fun hx hy => step_ord hy hx) (hv _ h)
        (hx.1.1 w hw)).trans ord_strict.injective.eq_iff
    constructor
    · rintro ⟨v,h,hh,c,hc⟩
      have := (he v h).mp hh;have := (hr v h c).mp hc;omega
    · intro eq
      have h : 16*i < lim (C.s w) := by have := hx.2 _ hw;omega
      exact ⟨_,h,(he _ h).mpr rfl,⟨x w%16,by omega⟩,(hr _ h _).mpr (by simp;omega)⟩
  · apply D.en
    apply D.and (D.iter14 (Defined.repD (F := Step) (fun a b => D.step a b) 16) I.last.up I.last.obj)
    apply D.finite;intro c
    exact Defined.repD (F := Step) (fun a b => D.step a b) c.val I.last.obj hx.obj.up.up
end
end HFSplit.FO
