module

public import V14.Base

@[expose] public section

/-!
# A bounded matrix for a c.e. test over hereditarily finite sets

This is the HF language, distinct from the pure membership formulas
interpreted at a finite level. Here `D` means definability by a bounded
formula. `S` allows one further parameter B which bounds the search
for auxiliary witnesses. Every B must be sound. For a true assertion
all sufficiently large B = V_h must work. This distinction permits a
single existential witness even across a bounded family of searches.
`Rec.lean` builds numerical graphs, `Jump.lean` handles halting, and
`Jensen.lean` passes from a number to an arbitrary HF input.
-/
/- A witness B bounds the auxiliary existential quantifiers. Soundness is for
   every B, completeness for sufficiently large B = V_h. In particular this
   does not require a bounded definition of "B is V_h". -/
namespace HF14
open V14Audit HFSplit Classical
noncomputable section
set_option maxHeartbeats 3000000
abbrev B (x y : ℕ) := x.testBit y = true
def univ (h : ℕ) := 2 ^ level h - 1
theorem inside (h x) : B (univ h) x ↔ x < level h := by
  simp [B,univ,Nat.testBit_two_pow_sub_one]

structure Ctx (W : Type) where
  k : ℕ
  a : W → ℕ → Fin k → ℕ
  A : W → Oracle
  idx : Fin k
  atB : ∀ w b, a w b idx = b

variable {W : Type} {C : Ctx W} {x y z : W → ℕ} {P Q : W → Prop}

def Ctx.ext (C : Ctx W) (f : ℕ → ℕ := id) : Ctx (W × ℕ) where
  k := C.k+1
  a w b := Fin.cons (f w.2) (C.a w.1 b)
  A w := C.A w.1
  idx := C.idx.succ
  atB _ _ := by simp [C.atB]

abbrev Ctx.obj (C : Ctx W) := C.ext id
abbrev Ctx.num (C : Ctx W) := C.ext ord
def V (C : Ctx W) (x : W → ℕ) := ∃ i, ∀ w b, C.a w b i = x w
def Num (C : Ctx W) (x : W → ℕ) := V C (fun w => ord (x w))
def test (C : Ctx W) (p : BF C.k) (w : W) (b : ℕ) :=
  p.sat (fun _ => True) (C.A w) (C.a w b)
def D (C : Ctx W) (P : W → Prop) := ∃ p, ∀ w b, test C p w b ↔ P w
def S (C : Ctx W) (P : W → Prop) :=
  ∃ p, ∀ w, (∀ b, test C p w b → P w) ∧
    (P w → ∃ l, ∀ h ≥ l, test C p w (univ h))

theorem V.up {f} (h : V C x) : V (C.ext f) (fun w => x w.1) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i.succ,fun _ _ => by simp [Ctx.ext,hi]⟩
theorem Num.up {f} (h : Num C x) : Num (C.ext f) (fun w => x w.1) := V.up h
theorem V.last : V C.obj Prod.snd := ⟨(0 : Fin (C.k+1)), fun _ _ => rfl⟩
theorem Num.last : Num C.num Prod.snd := ⟨(0 : Fin (C.k+1)),fun _ _ => rfl⟩
theorem Num.obj (h : Num C x) : V C (fun w => ord (x w)) := h

theorem V.eq (h : V C x) (k : V C y) : D C fun w => x w = y w := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.eq i j,fun _ _ => by simp [test,BF.sat,hi,hj]⟩
theorem V.bit (h : V C x) (k : V C y) : D C fun w => B (x w) (y w) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k
  exact ⟨.mem j i,fun _ _ => by simp [test,BF.sat,hi,hj,B]⟩
theorem V.ask (h : V C x) (k : V C y) (l : V C z) :
    D C fun w => atomX (C.A w) (x w) (y w) (z w) := by
  obtain ⟨i,hi⟩ := h; obtain ⟨j,hj⟩ := k; obtain ⟨m,hm⟩ := l
  exact ⟨.ask i j m,fun _ _ => by simp [test,BF.sat,hi,hj,hm]⟩

theorem D.iff (h : D C P) (he : ∀ w, P w ↔ Q w) : D C Q := by
  rwa [← show P = Q from funext fun w => propext (he w)]
theorem S.iff (h : S C P) (he : ∀ w, P w ↔ Q w) : S C Q := by
  rwa [← show P = Q from funext fun w => propext (he w)]
theorem D.s (h : D C P) : S C P := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun w => ⟨fun b => (hp w b).mp, fun hw => ⟨0,fun _ _ => (hp w _).mpr hw⟩⟩⟩
theorem D.not (h : D C P) : D C fun w => ¬P w := by
  obtain ⟨p,hp⟩ := h
  exact ⟨.neg p,fun w b => not_congr (hp w b)⟩
theorem D.and (h : D C P) (k : D C Q) : D C fun w => P w ∧ Q w := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := k
  exact ⟨.conj p q,fun w b => and_congr (hp w b) (hq w b)⟩
theorem D.or (h : D C P) (k : D C Q) : D C fun w => P w ∨ Q w :=
  (h.not.and k.not).not.iff fun _ => by tauto
theorem D.imp (h : D C P) (k : D C Q) : D C fun w => P w → Q w :=
  (h.not.or k).iff fun _ => by tauto
theorem S.and (h : S C P) (k : S C Q) : S C fun w => P w ∧ Q w := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := k
  refine ⟨.conj p q,fun w => ⟨fun b h' => ⟨(hp w).1 b h'.1,(hq w).1 b h'.2⟩,?_⟩⟩
  rintro ⟨a,b⟩
  obtain ⟨l,hl⟩ := (hp w).2 a; obtain ⟨m,hm⟩ := (hq w).2 b
  exact ⟨max l m,fun _ ht => ⟨hl _ (le_trans (le_max_left ..) ht),hm _ (le_trans (le_max_right ..) ht)⟩⟩
theorem D.ex {F : W → ℕ → Prop} (hx : V C x) (h : D C.obj fun w => F w.1 w.2) :
    D C fun w => ∃ u, B (x w) u ∧ F w u := by
  obtain ⟨i,hi⟩ := hx; obtain ⟨p,hp⟩ := h
  refine ⟨.exIn i p,fun w b => ?_⟩
  simp only [test,BF.sat,hi,true_and]
  exact exists_congr fun u => and_congr_right fun _ => hp (w,u) b
theorem D.all {F : W → ℕ → Prop} (hx : V C x) (h : D C.obj fun w => F w.1 w.2) :
    D C fun w => ∀ u, B (x w) u → F w u :=
  (D.ex (F := fun w u => ¬ F w u) hx h.not).not.iff fun _ => by simp

theorem S.ex {F : W → ℕ → Prop} (h : S C.obj fun w => F w.1 w.2) :
    S C fun w => ∃ u, F w u := by
  obtain ⟨p,hp⟩ := h
  refine ⟨.exIn C.idx p,fun w => ⟨?_,?_⟩⟩
  · rintro b ⟨u,_,_,hu⟩
    exact ⟨u,(hp (w,u)).1 b hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨l,hl⟩ := (hp (w,u)).2 hu
    refine ⟨l+u+1,fun t ht => ⟨u,trivial,?_,hl _ (by omega)⟩⟩
    rw [C.atB];exact (inside _ _).mpr (lt_of_lt_of_le (show u < t by omega) (level_strict.id_le t))

theorem V.empty (h : V C x) : D C fun w => x w = 0 := by
  apply (D.all (F := fun _ i => ¬ i = i) h (V.last.eq V.last).not).iff
  intro w
  constructor
  · intro hh;apply Nat.eq_of_testBit_eq
    intro i;exact Bool.eq_iff_iff.mpr (by simp [show ¬ B (x w) i from fun hi => hh i hi rfl,B] at *)
  · intro hh; simp [B,hh]
def Next (x y : ℕ) := (∀ z, B x z → B y z) ∧ B y x ∧ ∀ z, B y z → B x z ∨ z = x
theorem V.next (h : V C x) (k : V C y) : D C fun w => Next (x w) (y w) := by
  unfold Next
  apply D.and
  · apply D.all h;exact k.up.bit V.last
  apply D.and (k.bit h)
  apply D.all k; exact (h.up.bit V.last).or (V.last.eq h.up)
theorem next_iff {x y} : Next (ord x) y ↔ y = ord (x+1) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
    rw [bit_ord_succ]
    exact ⟨h.2.2 i,by rintro (h'|rfl);exact h.1 _ h';exact h.2.1⟩
  · rintro rfl
    exact ⟨fun i hi => (bit_ord_succ x i).mpr (.inl hi),
      (bit_ord_succ x _).mpr (.inr rfl),fun i => (bit_ord_succ x i).mp⟩
def Simple (x y : ℕ) := y = 0 ∨ ∃ z, B x z ∧ Next z y
theorem V.simple (h : V C x) (k : V C y) : D C fun w => Simple (x w) (y w) := by
  apply D.or k.empty;apply D.ex h;exact V.last.next k.up
theorem V.isOrd (h : V C x) : D C fun w => ∃ n, x w = ord n := by
  have hd : D C fun w => Simple (x w) (x w) ∧ ∀ y, B (x w) y → Simple (x w) y := by
    apply D.and (h.simple h);apply D.all h;exact h.up.simple V.last
  apply hd.iff;intro w
  constructor
  · intro hw
    suffices ∀ y, (y = x w ∨ B (x w) y) → ∃ n, y = ord n from this _ (.inl rfl)
    intro y; induction y using Nat.strong_induction_on with
    | ind y ih =>
      intro hy
      have hh : Simple (x w) y := by rcases hy with rfl|hy;exact hw.1;exact hw.2 _ hy
      rcases hh with h0|⟨z,hz,hs⟩
      · exact ⟨0,h0⟩
      obtain ⟨n,rfl⟩ := ih z (mem_smaller hs.2.1) (.inr hz)
      exact ⟨n+1,next_iff.mp hs⟩
  · rintro ⟨n,hn⟩
    rw [hn]
    have aux (m) (hm : m ≤ n) : Simple (ord n) (ord m) := by
      cases m with
      | zero => exact .inl rfl
      | succ m => exact .inr ⟨ord m,(bit_ord n _).mpr ⟨m,hm,rfl⟩,next_iff.mpr rfl⟩
    refine ⟨aux n le_rfl,fun y hy => ?_⟩
    obtain ⟨m,hm,rfl⟩ := (bit_ord n y).mp hy
    exact aux m hm.le

theorem S.en {F : W → ℕ → Prop} (h : S C.num fun w => F w.1 w.2) :
    S C fun w => ∃ u, F w u := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := V.last.isOrd (C := C.obj)
  refine ⟨.exIn C.idx (.conj q p),fun w => ⟨?_,?_⟩⟩
  · rintro b ⟨u,_,_,hu,hh⟩
    obtain ⟨n,rfl⟩ := (hq (w,u) b).mp hu
    exact ⟨n,(hp (w,n)).1 b hh⟩
  · rintro ⟨n,hn⟩
    obtain ⟨l,hl⟩ := (hp (w,n)).2 hn
    refine ⟨l+n+1,fun t ht => ⟨ord n,trivial,?_,(hq (w,ord n) _).mpr ⟨n,rfl⟩,hl _ (by omega)⟩⟩
    rw [C.atB];exact (inside _ _).mpr (ord_lt (by omega))

theorem S.all {F : W → ℕ → Prop} (hx : Num C x) (h : S C.num fun w => F w.1 w.2) :
    S C fun w => ∀ i < x w, F w i := by
  obtain ⟨j,hj⟩ := hx;obtain ⟨p,hp⟩ := h
  refine ⟨.neg (.exIn j (.neg p)),fun w => ?_⟩
  have he (b) : test C (.neg (.exIn j (.neg p))) w b ↔
      ∀ i < x w, test C.num p (w,i) b := by
    simp only [test,BF.sat,hj,true_and,not_exists,not_and,not_not]
    constructor
    · exact fun hh i hi => hh _ ((bit_ord _ _).mpr ⟨_,hi,rfl⟩)
    · intro hh u hu
      obtain ⟨i,hi,rfl⟩ := (bit_ord _ _).mp hu
      exact hh i hi
  constructor
  · exact fun b hb i hi => (hp (w,i)).1 b ((he b).mp hb i hi)
  · intro hh
    choose l hl using fun i : Fin (x w) => (hp (w,i.val)).2 (hh i i.isLt)
    exact ⟨Finset.univ.sup l,fun _ ht => (he _).mpr fun i hi =>
      hl ⟨i,hi⟩ _ ((Finset.le_sup (f := l) (Finset.mem_univ _)).trans ht)⟩
end
end HF14
