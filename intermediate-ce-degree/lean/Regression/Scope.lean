import V14
/- Moving every witness binder across the guard in display (11). -/
namespace Review
open HFSplit HFSplit.FO V14Audit V14Audit.Library DepthComparison
noncomputable section
set_option maxHeartbeats 1200000

/-- Push the guard into the witness block, shifting its free variables at every step. -/
def under {k : ℕ} : ℕ → Form k → Form k → Form k
  | n+1, g, .ex p => .ex (under n (ren Fin.succ g) p)
  | _, g, p => .conj g p

theorem under_spec {k} (n) (g p : Form k) (M a) :
    (under n g p).sat M a ↔ g.sat M a ∧ p.sat M a := by
  induction n generalizing k a with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p <;> try rfl
    rename_i f
    have aux (z) : (ren Fin.succ g).sat M (z::a) ↔ g.sat M a :=
      ren_sat Fin.succ g M (fun _ => List.getD_cons_succ)
    simp only [under,Form.sat,ih,aux]
    exact ⟨fun ⟨z,hz,h,hf⟩ => ⟨h,z,hz,hf⟩,fun ⟨h,z,hz,hf⟩ => ⟨z,hz,h,hf⟩⟩

def block {k} : ℕ → Form k → Prop
  | 0, _ => True
  | n+1, .ex p => block n p
  | _, _ => False

theorem close_block (n b) (f : Form (n+4)) (h : block b f) :
    block (b+n) (close n f) := by
  induction n generalizing b with
  | zero => exact h
  | succ n ih =>
    rw [close, show b+(n+1)=b+1+n by omega]
    exact ih (b+1) (.ex f) h

theorem under_depth {k l} (n) (g : Form k) (σ : Fin l → Fin k) (p : Form l) (h : block n p) :
    (under n g (ren σ p)).depth = max (g.depth+n) p.depth := by
  induction n generalizing k l with
  | zero =>
    rw [show under 0 g (ren σ p) = .conj g (ren σ p) by cases ren σ p <;> rfl,
      Form.depth,ren_depth,Nat.add_zero]
  | succ n ih =>
    cases p <;> simp only [block] at h
    rename_i f
    rw [ren,under,Form.depth,ih _ _ _ h,ren_depth,Form.depth]
    omega

def front (L : Library) (n) (f : Form (n+4)) : Form 2 :=
  .ex (.ex (.ex (.ex (under n L.guard (ren ![4,0,2,1] (close n f))))))

theorem front_spec (L : Library) (n) (f : Form (n+4)) (M a) :
    (front L n f).sat M a ↔ (L.wrap (close n f)).sat M a := by
  simp only [front,wrap,Form.sat,under_spec]

theorem front_depth (L : Library) (n) (f : Form (n+4)) :
    (front L n f).depth = max L.guard.depth f.depth + n + 4 ∧
    (L.wrap (close n f)).depth ≤ (front L n f).depth ∧
    (front L n f).depth ≤ (L.wrap (close n f)).depth + n := by
  have h : block n (close n f) := by
    simpa using close_block n 0 f (by cases f <;> trivial)
  simp only [front,Form.depth,under_depth _ _ _ _ h,wrap_depth,close_depth]
  omega

theorem front_one_more {L : Library} {n} {f : Form (n+4)} {E : ℕ → ℕ → ℕ → Prop}
    (h : Inspects E (L.wrap (close n f))) (hb : ∀ e i t, E e i t → e ≤ t/16) :
    OneMore E (2 + (front L n f).depth) := by
  apply lemma6 _ hb
  intro s hs e he U hu
  exact (front_spec ..).trans (h s hs e he U hu)

#print axioms under_spec
#print axioms close_block
#print axioms under_depth
#print axioms front_spec
#print axioms front_depth
#print axioms front_one_more
end
end Review
