module

public import HFSplit

@[expose] public section

/-!
# Lemma 4 with an arbitrary target structure

On the finite source structure, the code of a tuple determines its
Scott–Hintikka formula. On the target, use any binary relation R and an
assignment v. `scott_step` transfers both extension requirements from
the formula to this semantics. Induct on the tested formula to get
`realizes_agree`. In the other direction use the characteristic sentence
itself as one of the sentences of depth at most r.
-/
/- Lemma 4 with an arbitrary target membership structure, possibly infinite. -/
namespace V14Audit
open HFSplit Form
universe u
variable {A : Type u} (R : A → A → Prop)
def realize {k} (v : Fin k → A) : Form k → Prop
  | .bot => False
  | .eq i j => v i = v j
  | .mem i j => R (v i) (v j)
  | .neg p => ¬ realize v p
  | .conj p q => realize v p ∧ realize v q
  | .ex p => ∃ a, realize (Fin.cons a v) p

variable {R} {k M r : ℕ} {v : Fin k → A} {a : Env}
theorem all_real {f : ℕ → Form k} {n} :
    realize R v (allOf f n) ↔ ∀ i < n, realize R v (f i) := by
  induction n with
  | zero => simp [allOf,realize]
  | succ n ih => simp [allOf,realize,ih,Nat.forall_lt_succ_right]
theorem lit_real {p : Form k} {b} :
    realize R v (literal p b) ↔ (b = true ↔ realize R v p) := by
  cases b <;> simp [literal,realize]

def Atoms (R : A → A → Prop) (v : Fin k → A) (a : Env) := ∀ i j : Fin k,
   (a.getD i 0 = a.getD j 0 ↔ v i = v j) ∧
   ((a.getD j 0).testBit (a.getD i 0) = true ↔ R (v i) (v j))

theorem realize_codes {cs : List ℕ} {p : ℕ → Form k} :
    realize R v (everyCode cs p) ↔ ∀ c ∈ cs, realize R v (p c) :=
  all_real.trans (all_indices cs fun c => realize R v (p c))

theorem scott_step (ha : a.length = k) : realize R v (scott M (r+1) k a) ↔
    (∀ x < M, ∃ y, realize R (Fin.cons y v) (scott M r (k+1) (x::a))) ∧
    (∀ y, ∃ x < M, realize R (Fin.cons y v) (scott M r (k+1) (x::a))) := by
  unfold scott
  rw [describe]
  simp only [realize,realize_codes,all_extensions ha];push Not;rfl

theorem atomic_of_scott (ha : a.length = k) (hm : 0 < M) (hs : realize R v (scott M r k a)) :
    Atoms R v a := by
  induction r generalizing k a with
  | zero =>
    simp only [scott,describe,leaf ha,diagram,all_real] at hs
    intro i j
    have h := hs i i.isLt j j.isLt
    simp only [i.isLt,j.isLt,and_self,dite_true,realize,lit_real,decide_eq_true_eq] at h
    exact h
  | succ r ih =>
    obtain ⟨y,hy⟩ := ((scott_step ha).mp hs).1 0 hm
    intro i j
    simpa only [Fin.val_succ,List.getD_cons_succ,Fin.cons_succ] using ih (by simp [ha]) hy i.succ j.succ

theorem realizes_agree (ha : a.length = k) (hm : 0 < M) (p : Form k) (hd : p.depth ≤ r)
    (hs : realize R v (scott M r k a)) : p.sat M a ↔ realize R v p := by
  induction p generalizing r a with
  | bot => rfl
  | eq i j => exact (atomic_of_scott ha hm hs i j).1
  | mem i j => exact (atomic_of_scott ha hm hs i j).2
  | neg _ ih => exact not_congr (ih ha hd hs)
  | conj p q ih jh =>
    exact and_congr (ih ha ((le_max_left ..).trans hd) hs)
      (jh ha ((le_max_right ..).trans hd) hs)
  | ex p ih =>
    cases r with
    | zero => simp [depth] at hd
    | succ r =>
      have hd' := Nat.le_of_succ_le_succ hd
      obtain ⟨h1,h2⟩ := (scott_step ha).mp hs
      constructor
      · rintro ⟨x,hx,h⟩
        obtain ⟨y,hy⟩ := h1 _ hx
        exact ⟨_,(ih (by simp [ha]) hd' hy).mp h⟩
      · rintro ⟨y,h⟩
        obtain ⟨x,hx,h'⟩ := h2 y
        exact ⟨_,hx,(ih (by simp [ha]) hd' h').mpr h⟩

theorem lemma4_arbitrary (R : A → A → Prop) {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (scott (size n) r 0 []).depth ≤ r ∧
      (realize R Fin.elim0 (scott (size n) r 0 []) ↔
      ∀ p : Form 0, p.depth ≤ r → (p.holds n ↔ realize R Fin.elim0 p)) :=
  ⟨depth_scott ..,fun hs p hd => realizes_agree (a := []) (k := 0) rfl (size_pos hn) p hd hs,
    fun h => (h _ (depth_scott ..)).mp ((sat_scott rfl rfl).mpr rfl)⟩
end V14Audit
