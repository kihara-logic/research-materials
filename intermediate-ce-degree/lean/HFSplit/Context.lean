module

public import HFSplit.Game

@[expose] public section

/-!
# Reading the formula constructions in Section 4

`D C P` means there exists ONE membership formula defining P on every
admissible assignment w of the context C, including variable ambient s.
`T C x` supplies a definable graph and a proof that its value fits in the
domain. `N C x` does the same for the ordinal of a number. `C.new` introduces
an object, `up` lifts earlier variables, `D.bind` substitutes a definable
value, and `D.guard` lets the second conjunct use the first as a hypothesis.
These operations construct formulas in the original language. They add
no symbols to the finite structure.
-/
namespace HFSplit.FO
open Form Classical
noncomputable section

/-- A family of assignments on which a single formula is required to work. -/
structure Ctx (W : Type) where
  s : W → ℕ
  k : ℕ
  a : W → Env
  ok : W → Prop
  big : ∀ w, ok w → 33 ≤ s w

variable {W X : Type} {C : Ctx W}

def D (C : Ctx W) (P : W → Prop) : Prop :=
  ∃ f : Form C.k, ∀ w, C.ok w → (f.sat (size (C.s w)) (C.a w) ↔ P w)

def Ctx.push (C : Ctx W) (p : W → X → Prop) (r : W → X → ℕ) : Ctx (W × X) where
  s w := C.s w.1
  k := C.k+1
  a w := r w.1 w.2 :: C.a w.1
  ok w := C.ok w.1 ∧ p w.1 w.2
  big _ h := C.big _ h.1

abbrev Ctx.new (C : Ctx W) := C.push (fun w i => i < size (C.s w)) (fun _ i => i)

def T (C : Ctx W) (x : W → ℕ) :=
  (∀ w, C.ok w → x w < size (C.s w)) ∧ D C.new (fun w => w.2 = x w.1)

def N (C : Ctx W) (x : W → ℕ) := T C (fun w => ord (x w))
abbrev B (y x : ℕ) := Nat.testBit y x = true

def ren {m n : ℕ} (σ : Fin m → Fin n) (p : Form m) : Form n := match p with
  | .bot => .bot
  | .eq x y => .eq (σ x) (σ y)
  | .mem x y => .mem (σ x) (σ y)
  | .neg f => .neg (ren σ f)
  | .conj f g => .conj (ren σ f) (ren σ g)
  | .ex f => .ex (ren (Fin.cases 0 (fun i => (σ i).succ)) f)

theorem ren_sat {m n : ℕ} (σ : Fin m → Fin n) (p : Form m) {a b : Env} (M : ℕ)
    (h : ∀ i, b.getD (σ i) 0 = a.getD i 0) :
    (ren σ p).sat M b ↔ p.sat M a := by
  induction p generalizing n a b with
  | bot => rfl
  | eq i j | mem i j => simp only [ren,sat,h]
  | neg _ ih => exact not_congr (ih σ h)
  | conj _ _ ih jh => exact and_congr (ih σ h) (jh σ h)
  | ex _ ih =>
    simp only [ren,sat]
    refine exists_congr fun x => and_congr_right fun _ => ih _ ?_
    intro i
    cases i using Fin.cases <;> simp [List.getD_eq_getElem?_getD] at *
    exact h _

variable {P Q : W → Prop} {x y : W → ℕ} {p : W → X → Prop} {r : W → X → ℕ}

theorem D.iff (h : D C P) (e : ∀ w, C.ok w → (P w ↔ Q w)) : D C Q := by
  obtain ⟨f,h⟩ := h
  exact ⟨f,fun w hw => (h w hw).trans (e w hw)⟩

theorem D.and (h : D C P) (k : D C Q) : D C fun w => P w ∧ Q w := by
  obtain ⟨f,h⟩ := h; obtain ⟨g,k⟩ := k
  exact ⟨.conj f g,fun w hw => and_congr (h w hw) (k w hw)⟩

theorem D.not (h : D C P) : D C fun w => ¬P w := by
  obtain ⟨f,h⟩ := h
  exact ⟨.neg f,fun w hw => not_congr (h w hw)⟩

theorem D.or (h : D C P) (k : D C Q) : D C fun w => P w ∨ Q w :=
  (h.not.and k.not).not.iff fun _ _ => by tauto

theorem D.imp (h : D C P) (k : D C Q) : D C fun w => P w → Q w :=
  (h.not.or k).iff fun _ _ => by tauto

theorem D.both (h : D C P) (k : D C Q) : D C fun w => P w ↔ Q w :=
  ((h.imp k).and (k.imp h)).iff fun _ _ => by tauto

theorem D.const (P : Prop) : D C (fun _ => P) := by
  by_cases h : P
  · exact ⟨.neg .bot,by simp [sat,h]⟩
  · exact ⟨.bot,by simp [sat,h]⟩

theorem D.up (h : D C P) : D (C.push p r) fun w => P w.1 := by
  obtain ⟨f,h⟩ := h
  exact ⟨ren Fin.succ f, fun w hw =>
    (ren_sat Fin.succ f _ (b := r w.1 w.2 :: C.a w.1) (a := C.a w.1) (fun _ => List.getD_cons_succ)).trans (h _ hw.1)⟩

theorem T.up (h : T C x) : T (C.push p r) fun w => x w.1 := by
  obtain ⟨hx,f,hf⟩ := h
  refine ⟨fun w hw => hx _ hw.1,ren (Fin.cases (0 : Fin (C.k+2)) fun i => i.succ.succ) f,?_⟩
  rintro ⟨⟨w,u⟩,v⟩ ⟨⟨hw,_⟩,hv⟩
  apply Iff.trans _ (hf (w,v) ⟨hw,hv⟩)
  apply ren_sat
  intro i
  cases i using Fin.cases <;> rfl

theorem N.up (h : N C x) : N (C.push p r) fun w => x w.1 := T.up h

theorem T.var {i : Fin C.k} (h : ∀ w, C.ok w → x w < size (C.s w))
    (e : ∀ w, C.ok w → (C.a w).getD i 0 = x w) : T C x :=
  ⟨h,.eq (0 : Fin (C.k+1)) i.succ,fun w hw => by
    change (w.2 = (C.a w.1).getD i 0 ↔ _)
    rw [e _ hw.1]⟩

theorem T.last (h : ∀ w u, C.ok w → p w u → r w u < size (C.s w)) :
    T (C.push p r) fun w => r w.1 w.2 :=
  T.var (i := (0 : Fin (C.k+1))) (fun _ hw => h _ _ hw.1 hw.2) (fun _ _ => rfl)

theorem T.new : T C.new Prod.snd := T.last fun _ _ _ h => h

theorem D.ex {F : W → ℕ → Prop} (h : D C.new (fun w => F w.1 w.2)) :
    D C (fun w => ∃ i < size (C.s w), F w i) := by
  obtain ⟨f,h⟩ := h
  exact ⟨.ex f,fun w hw => exists_congr fun i => and_congr_right fun hi =>
    h (w,i) ⟨hw,hi⟩⟩

theorem D.all {F : W → ℕ → Prop} (h : D C.new (fun w => F w.1 w.2)) :
    D C (fun w => ∀ i < size (C.s w), F w i) :=
  (D.ex (F := fun w i => ¬F w i) h.not).not.iff fun _ _ => by simp

theorem D.bind {F : W → ℕ → Prop} (hx : T C x)
    (h : D C.new (fun w => F w.1 w.2)) : D C fun w => F w (x w) := by
  apply (D.ex (F := fun w i => i = x w ∧ F w i) (hx.2.and h)).iff
  intro w hw
  simp [hx.1 w hw]

theorem T.eq (hx : T C x) (hy : T C y) : D C (fun w => x w = y w) :=
  D.bind (F := fun w i => i = y w) hx hy.2

theorem T.bit (hy : T C y) (hx : T C x) : D C (fun w => B (y w) (x w)) :=
  D.bind (F := fun w i => B (y w) i) hx
    (D.bind (F := fun w j => B j w.2) (T.up (p := fun w i => i < size (C.s w)) (r := fun _ i => i) hy)
      ⟨.mem (1 : Fin (C.k+2)) (0 : Fin (C.k+2)),fun _ _ => Iff.rfl⟩)

theorem N.eq (hx : N C x) (hy : N C y) : D C fun w => x w = y w :=
  (T.eq hx hy).iff fun _ _ => ord_strict.injective.eq_iff

theorem N.lt (hx : N C x) (hy : N C y) : D C fun w => x w < y w :=
  (T.bit hy hx).iff fun _ _ => by simp [B,bit_ord,ord_strict.injective.eq_iff]

theorem N.le (hx : N C x) (hy : N C y) : D C fun w => x w ≤ y w :=
  (hy.lt hx).not.iff fun _ _ => not_lt

theorem N.const (i : ℕ) (hi : ∀ w, C.ok w → i < 2*C.s w) : N C (fun _ => i) :=
  ⟨fun w hw => ord_lt (hi w hw), .num i C.k,fun _ hw => sat_num _ _ _ _ _ hw.2⟩

/-- Relativized quantification over a sort represented by objects with a definable range. -/
theorem D.some {F : W → X → Prop} (r : W → X → ℕ)
    (hs : ∀ w i, C.ok w → p w i → r w i < size (C.s w))
    (hr : D C.new fun w => ∃ i, p w.1 i ∧ w.2 = r w.1 i)
    (h : D (C.push p r) (fun w => F w.1 w.2)) :
    D C fun w => ∃ i, p w i ∧ F w i := by
  obtain ⟨f,h⟩ := h
  let G := fun w i => f.sat (size (C.s w)) (i :: C.a w)
  have hg : D C.new (fun w => G w.1 w.2) := ⟨f,fun _ _ => Iff.rfl⟩
  apply (D.ex (F := fun w u => (∃ i, p w i ∧ u = r w i) ∧ G w u) (hr.and hg)).iff
  intro w hw
  constructor
  · rintro ⟨_,_,⟨i,hi,rfl⟩,hf⟩
    exact ⟨i,hi,(h (w,i) ⟨hw,hi⟩).mp hf⟩
  · rintro ⟨i,hi,hf⟩
    exact ⟨_,hs w i hw hi,⟨i,hi,rfl⟩,(h (w,i) ⟨hw,hi⟩).mpr hf⟩

/-- Put a known guard into the context. -/
abbrev Ctx.assume (C : Ctx W) (P : W → Prop) : Ctx W :=
  {C with ok := fun w => C.ok w ∧ P w, big := fun w h => C.big w h.1}

theorem D.weaken (h : D C P) : D (C.assume Q) P := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun w hw => hf w hw.1⟩

theorem T.weaken (h : T C x) : T (C.assume P) x := by
  obtain ⟨hx,f,hf⟩ := h
  exact ⟨fun w hw => hx w hw.1,f,fun w hw => hf w ⟨hw.1.1,hw.2⟩⟩

theorem N.weaken (h : N C x) : N (C.assume P) x := T.weaken h

theorem D.guard (h : D C P) (g : D (C.assume P) Q) : D C fun w => P w ∧ Q w := by
  obtain ⟨f,hf⟩ := g
  have hh : D C (fun w => f.sat (size (C.s w)) (C.a w)) := ⟨f,fun _ _ => Iff.rfl⟩
  exact (h.and hh).iff fun w hw => and_congr_right fun hp => hf w ⟨hw,hp⟩

end
end HFSplit.FO
