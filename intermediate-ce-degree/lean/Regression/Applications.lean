import V14
/- Verify the statements at the interfaces between the modules. -/
namespace Review
open HFSplit V14Audit V14Comparison HF14 Classical Paper
noncomputable section
set_option maxHeartbeats 1600000

/-- The entry checker alone does not enforce that values are Boolean. -/
theorem not_a_bit : ∃ σ, Checks (fun _ => True) σ ∧ ¬ wellFormed σ := by
  let x := kp (ord (Q 0)) (kp (ord (N 0)) (ord (K 0)))
  obtain ⟨σ,hs⟩ := finite_image 1 (fun _ => kp x (ord 2))
  refine ⟨σ,?_,?_⟩
  · intro z hz
    obtain ⟨_,_,rfl⟩ := (hs z).mp hz
    exact ⟨_,_,_,_,rfl,iff_of_true (by decide) ((ask_iff _ 0).mpr trivial)⟩
  · intro hw
    obtain ⟨i,b,h⟩ := hw _ ((hs _).mpr ⟨0,by decide,rfl⟩)
    have he : 2 = b.toNat := ord_strict.injective (kp_inj h).2
    cases b <;> simp at he

/-- Both conjuncts of (7) for the very same delta used for the quantitative bound. -/
theorem joint_matrix :
    ∃ ρ κ : BF 3, ∃ L : Library,
      freeOfOracle ρ ∧
      (∀ e σ A, onGraph (e,σ) ↔ ∃ v, ρ.sat (fun _ => True) A ![ord e,σ,v]) ∧
      (∀ e σ v A, wellFormed σ →
        (κ.sat (fun _ => True) A ![ord e,σ,v] ↔ agrees σ A)) ∧
      (let p : BF (2+1) := .conj ρ κ
       let M := semantic (n := 2) p
       (∀ A e, Jump A e ↔ ∃ w, M.eval A e w) ∧
       Detect M (L.c1 p) ∧ PrimrecRel (J M) ∧
       (∀ e t, count (drop M e) t ≤ g (L.c1 p) e) ∧
       (∀ e t, count (change M e) t ≤ 2*g (L.c1 p) e+1) ∧
       (∀ e, ∃ b, ∀ t ≥ b, J M e t ↔ Jump paperSplit e) ∧
       TruthTable (Jump paperSplit) Halt) := by
  obtain ⟨a,ha⟩ := sigma1_HF onGraph_re
  have hy : V raw (fun w => w.2.1) := ⟨(1 : Fin 3),fun _ _ => rfl⟩
  obtain ⟨κ,hκ⟩ := D.checks hy
  have hr (e σ A) : onGraph (e,σ) ↔ ∃ v, a.erase.sat (fun _ => True) A ![ord e,σ,v] :=
    (ha e σ empty).trans (exists_congr fun v => (a.erased _ A).symm)
  have hc (e σ v A) (hσ : wellFormed σ) :
      (κ : BF 3).sat (fun _ => True) A ![ord e,σ,v] ↔ agrees σ A :=
    (hκ (e,σ,A) v).trans (checks_sparse hσ _)
  obtain ⟨L⟩ := library
  let p : BF (2+1) := .conj a.erase κ
  let M := semantic (n := 2) p
  have hj (A e) : Jump A e ↔ ∃ w, M.eval A e w := by
    rw [← record_iff]
    have pair (w : Fin 2 → ℕ) : env e w = ![ord e,w 0,w 1] := by
      funext i;fin_cases i <;> rfl
    change fromRecords onGraph A e ↔ ∃ w : Fin 2 → ℕ, p.sat (fun _ => True) A (env e w)
    constructor
    · rintro ⟨σ,hσ,hg⟩
      obtain ⟨v,hv⟩ := (hr e σ A).mp hσ
      refine ⟨![σ,v],?_⟩
      rw [pair]
      exact ⟨hv,(hc e σ v A (onGraph_well _ _ hσ)).mpr hg⟩
    · rintro ⟨w,hw⟩
      rw [pair] at hw
      have hσ := (hr e (w 0) A).mpr ⟨w 1,hw.1⟩
      exact ⟨_,hσ,(hc _ _ _ A (onGraph_well _ _ hσ)).mp hw.2⟩
  have h6 := L.lemma6a p
  rw [show paperSplit = Split from funext fun x => propext (paperSplit_iff x)]
  refine ⟨a.erase,κ,L,erase_free _,hr,hc,hj,h6,prJ p,injury_bound h6,change_bound h6,?_,
    (proposition8_of_inspection (M := M) (L.inspect1 p) (prJ p) hj).1⟩
  intro e
  obtain ⟨b,hb⟩ := convergence h6 e
  exact ⟨b,fun t ht => (hb t ht).trans (hj Split e).symm⟩

open Nat.Partrec Nat.Partrec.Code in
theorem agreement_count {a : Code} (ha : predicts a) {q i} (hq : 0 < q)
    (h : matchCount a (q,i)) : stageRef i q i = refSet q i := by
  obtain ⟨j,hj,_,he,hv⟩ := h
  have ex := ha q j _ hq hj hv
  have eq : Exact q i (refs i q i).card :=
    ⟨⟨i,rfl⟩,fun t => by rw [← refs_congr he t];exact ex.2 t⟩
  have card := (exact_iff _ _ _).mp eq
  apply Finset.eq_of_subset_of_card_le
  · intro S hs
    obtain ⟨s,hp,_,hs',he'⟩ := mem_stageRef.mp hs
    exact (refSet_spec ..).mpr ⟨s,hp,hs',he'⟩
  · rw [stageRef_card,card]

/-- A literal sentence-set version of the contradiction in Proposition 11. -/
theorem fresh_theory {q n i b s} (hi : 0 < i) (hib : i ≤ b) (hbs : b < s)
    (hni : theory (2*q) n = theory (2*q) i)
    (hns : theory (2*q) n = theory (2*q) s)
    (ψ : Form 0) (hd : ψ.depth ≤ 2*q+1)
    (cut : ∀ j, 0 < j → (ψ.holds j ↔ b < j)) :
    theory (2*q+1) s ∈ refSet q i ∧ theory (2*q+1) s ∉ stageRef i q i := by
  have hs : 0 < s := by omega
  refine ⟨(refSet_spec ..).mpr ⟨s,hs,hns.symm.trans hni,rfl⟩,?_⟩
  intro hh
  obtain ⟨u,hu,hui,_,he⟩ := mem_stageRef.mp hh
  have mem : ψ ∈ theory (2*q+1) s := ⟨hd,(cut _ hs).mpr hbs⟩
  rw [← he] at mem
  exact (not_lt_of_ge (hui.trans hib)) ((cut _ hu).mp mem.2)

#print axioms not_a_bit
#print axioms joint_matrix
#print axioms agreement_count
#print axioms fresh_theory
end
end Review
