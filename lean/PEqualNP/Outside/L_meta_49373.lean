import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_49373
def packHex (digits : List ℕ) : ℕ :=
  digits.foldl (fun a b => Nat.lor (Nat.shiftLeft a 64) b) 0
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 0x253
def AA : Nat := (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xfff7ffebfffbfffa, 0xef7bf7bf7ff7ff7f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0x0])
def HX : Nat := (packHex [0x80, 0x100020100020108, 0x421400010000402, 0x1400010800020000, 0x2000020000100000, 0x0])
def HY : Nat := (packHex [0x40000, 0x8000100008000400, 0x400040004000a88, 0x8001400040005, 0x1084084080080000, 0x0, 0x0, 0x0, 0x0, 0x0])
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.add n 1)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := match t with | 0 => false | _+1 => true
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := match t with | 0 => false | n+1 => h n
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(63,84), (84,105), (105,125), (125,145), (145,163), (163,168), (168,186), (186,188), (188,193), (193,202), (202,220), (220,238), (238,240), (240,245), (245,250), (250,259), (259,264), (264,273), (273,288), (288,297), (297,312), (312,327)]
def segsY : List (ℕ × ℕ) := [(327,339), (339,351), (351,358), (358,363), (363,370), (370,375), (375,380), (380,384), (384,386), (386,402), (402,418), (418,420), (420,435), (435,451), (451,455), (455,457), (457,459), (459,474), (474,490), (490,506), (506,522), (522,539), (539,556), (556,575), (575,594)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_49373.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_49373.X → L_meta_49373.X → Bool) → List L_meta_49373.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_49373.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_49373.X → L_meta_49373.X → Bool) → List L_meta_49373.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_49373.X.s e))
end sound
def rawP : List ℕ := [(packHex [0x3fffc0000000, 0x1fffc00003800000, 0x1fffc7001f, 0x81fbff8000486090, 0xc12090c110848210, 0x248e092382210241, 0xe08485c1212c1212, 0xc121960944b55555, 0x555555555550b7b7, 0x16dee2db716db89f, 0xb89fb89fb89f7570, 0xef70eee877b877ba, 0xe73b73b70f70f700, 0x1fe0001fef0, 0x3debfffeffff801, 0xebfffef7fffc0000, 0x1ffffdffffefffff, 0xaaaaaaaaaaaaaaaa]), (packHex [0x7fff800000001fff, 0xc0001fff8800003f, 0xff1fffc0001003c0, 0x3c03ff800095a12b, 0x42512b4261094424, 0x4a3212cc84c244aa, 0x21095a4256542565, 0x42562a1299566666, 0x6666666666615adb, 0x2b67656db2b6d96a, 0xd96ad96ad975b133, 0x33b33b6199d999da, 0x6b59b59b35b35b00, 0xfffc00fffc00f7, 0xf81e80000ffffbfc, 0x80000f7fffdffff, 0xc00001ffffefffff, 0xcccccccccccccccc]), (packHex [0x3ffff, 0x1fffc000, 0x1fffa03fff80, 0x1fffdfffc07800, 0x3df800000126c24d, 0x84924d84b2124844, 0x935c2497096f0933, 0x7926c049b9849b9, 0x849b4c24ae678787, 0x8787878787826d4d, 0x4db5a9b4d4da6a74, 0x6a746a746a78d455, 0xdad5d1a2ed6aed68, 0xd68d6ad58d58d7f, 0xfe000000fffdfe07, 0xfbc0bfffe00003fd, 0xe00000f00001ffff, 0xdffffc00000fffff, 0xf0f0f0f0f0f0f0f0]), (packHex [0x1ffff80000, 0x1fffdfff, 0xdfffc000003fffbf, 0xff40000000007bdf, 0x80000000023b0476, 0x8e47608c4239ef1, 0x1c604718118451dc, 0x4223b088ece08ece, 0x8ec70473387f807, 0xf807f807f8038e6e, 0x7139ce26e71373b9, 0x73b973b973a2e006, 0x1ce61dcb0e730e70, 0xae72e70e62e62e7f, 0xfefffdfe00000007, 0xfbde0000000003fd, 0xebfffe000001ffff, 0xdffffdffffe00000, 0xff00ff00ff00ff00]), (packHex [0x1ffffbffff, 0x7fffbfffc0000000, 0x3fffbf, 0xff5fffdfffd70000, 0x3c3c787, 0x8f07878ff7bc1081, 0xe078781e1fef5e1f, 0x87bc3f0f0f00f0f0, 0xf0f80783c07fff8, 0x7fff80003f070, 0x7e3e0fc707e383c1, 0x83c183c183c30007, 0x9f079e0bcf83cf82, 0xc00300007307307f, 0xfefffdfefffdfef0, 0x3fd, 0xebfffef7fffc0000, 0x0, 0xffff0000ffff0000]), (packHex [0x1ffffbffff, 0x7fffbfffdfffdfff, 0xdfffdfffab800000, 0x0, 0x3fc07f8, 0xff7f80f07bfdef5, 0xff807fe01e081fe0, 0x43fc00ff000ff00, 0xff0007fc007ffff, 0xfff800000003ff80, 0x7fc00ff807fc03fe, 0x3fe03fe03fc0567, 0xe007e003f003f000, 0x307c07c07f, 0xfefffdfefffdfef7, 0xfbdebfffeffff800, 0x0, 0x0, 0xffffffff00000000])]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xfff7ffebfffbfffa, 0xef7bf7bf7ff7ff7f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0xfee8e8a8ea88e880])
def kmGroup0 : Array Nat := #[0x0, (packHex [0xb7b7, 0x16dee2db77fff89f, 0xb89fbbfff89f7570, 0xef70eee877bbfffa, 0xe73bf3bf7ff0f709, 0xc1219fe1219fef0, 0x93debfffeffff845, 0xebfffef7fffc2425, 0x9ffffdffffefffff, 0xaaaaaaaaaaaaaaaa]), (packHex [0x15adb, 0x2b676ffff2b6d96a, 0xdbfff96adbfff133, 0x33b7ffe3fff999da, 0x6b79b79b7ff35b12, 0xb4fffc4afffc4cf7, 0xf89e89464ffffbfc, 0x489544f7fffdffff, 0xc4aca9ffffefffff, 0xcccccccccccccccc]), 0x0, (packHex [0x26d4d, 0x7fffe9b4d4da6bff, 0xfa746a746bfff457, 0xfff5d1a3fffbfff8, 0xf68d7bf58d58d7f, 0xfe49b092fffdfe47, 0xfbc8bfffe492e3fd, 0xe12660f24d81ffff, 0xdffffc93698fffff, 0xf0f0f0f0f0f0f0f0]), 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe0ffe1f7f07ff07d, 0x3fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffc3, 0x17fc0f8ff81fffff, 0xffffffffffffffff, 0xffffffff0000ffff]), (packHex [0x3ffff, 0x7139ce26e71373ff, 0xfbfffbfffba2e007, 0xfff7ffeb0e730e70, 0xaf7bf70e62e62e7f, 0xfefffdfe8ec11887, 0xfbde238c08e303fd, 0xebfffe447611ffff, 0xdffffdffffe8e670, 0xff00ff00ff00ff00]), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup1 : Array Nat := #[0x0, (packHex [0x3ffff, 0x7fffeffff7fffbc1, 0x83c183c183c30007, 0xfff7ffebfffbfffa, 0xe00300007307307f, 0xfefffdfefffdfef7, 0x82103c0f0f03c3fd, 0xebfffef7fffde1e0, 0x1e1e01e1f00f0780, 0xffff0000ffff0000]), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbe3e007, 0xfff7ffebfffbfffa, 0xef7bf70e73e73e7f, 0xfefffdfefffdfef7, 0xfbde3f8f0fe3c3fd, 0xebfffef7fffdffff, 0xdffffdffffefe7f0, 0xffffff00ffffff00]), 0x0, (packHex [0x7ffff, 0xfffffa97ffffffff, 0xfe95fffffe8bfeff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdaffffdaffffde, 0xd7fb7ffffda7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x33333333ffffffff]), (packHex [0x7ffff, 0xfffffadfffffffff, 0xfe9ffffffe9fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffdaffffdafffffe, 0xd7ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xbbbbbbbbffffffff]), 0x0, 0x0]
def kmGroup2 : Array Nat := #[0x0, 0x0, (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xe007e003f003f000, 0x307c07c07f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbc1, 0x3fc0087f801fe00, 0x1fe001fe000ff800, 0xffffffff00000000]), 0x0, 0x0, 0x0, (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xfff7f1a3fffbfff8, 0xf68d7bf7cd7cd7f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbfd, 0xe3fe60f7fd81ffff, 0xdffffdff698fffff, 0xfffffffff0f0f0f0]), 0x0, (packHex [0x7ffff, 0xfffffffffe9247ff, 0xffffff6047ffff8f, 0xffffffffffff8847, 0x1ffc8fc8f08fffff, 0xffffffdbffffddef, 0xffbdfb6e3edb8fff, 0xdfb7c3ef6f47ffff, 0xfdbda7dbcd3ed769, 0x5555555555555555]), 0x0, (packHex [0x7ffff, 0xfffffffffeb6dfff, 0xffffff6adfffffbf, 0xffffffffffff99df, 0x7ffdbfdbffffffff, 0xffffffdbffffddff, 0xffbffb6e7fffffff, 0xdfb7c7ffffffffff, 0xfdbdafffffffffff, 0xdddddddddddddddd]), 0x0, (packHex [0x7ffff, 0xfffffffffeda6fff, 0xffffff746fffffdf, 0xffffffffffffffff, 0x1ffcdffff8dfffff, 0xffffffdbffffffef, 0xfffdfffffedbefff, 0xffb7e3ff6fc7ffff, 0xffffffdbedbfffff, 0xf5f5f5f5f5f5f5f5]), (packHex [0x471ff, 0xfffffffffffffc47, 0xfc47fc47ffffffff, 0xffffffffffffffff, 0xffffffffffffffb8, 0xff71fee3fffffffb, 0x8c21ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00ffffffffff]), (packHex [0x4f7ff, 0xfffffffffffffcdf, 0xfcdfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffb9, 0xff73fffffffffffb, 0x9fffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xaaffaaffffffffff])]
def kmGroup3 : Array Nat := #[(packHex [0x57bff, 0xfffffffffffffd6f, 0xfffffd6fffffffff, 0xffffffffffffffff, 0xffffffffffffffba, 0xfffffeebffffffff, 0xfcbfffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xccffccffffffffff]), (packHex [0x7ffff, 0xffffffffff9377ff, 0xffffffffffffff8f, 0xffffffffffff8e77, 0xbfffffcef2efffff, 0xffffffffffffddef, 0xfffffbee3efb8fff, 0xffffffef7f57ffff, 0xfffffffffffef779, 0xff55ff55ff55ff55]), (packHex [0x67dff, 0xffffffffffffffff, 0xfe77fe77ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff79fef3ffffffff, 0xffe9ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf0fff0ffffffffff]), (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xfff7ffebfffbfffa, 0xe00300307f07f07f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffe0, 0x1ffe01fff00fff80, 0xffffffffffff0000]), 0x0, 0x0, (packHex [0x7ffff, 0xfffffabaffffffff, 0xffffffffffffffff, 0xfffce5fe767ffffd, 0xffffffffffffffff, 0xffdf9fffdf9fffdf, 0xffffffffffffff67, 0xf7ffffdefcbfffff, 0xffffffffffffffff, 0x3333ffff3333ffff]), (packHex [0x7ffff, 0xfffffafbffffffff, 0xffffffffffffffff, 0xfffceffe77ffffff, 0xffffffffffffffff, 0xffdf9fffdf9fffff, 0xffffffffffffff67, 0xffffffffffffffff, 0xffffffffffffffff, 0xbbbbffffbbbbffff]), 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffe1c7ffff8f, 0xffffffffffffffff, 0xffff8fc8f38fffff, 0xffffffffffffffff, 0xffbdff6f3fdbcfff, 0xffffffffffffffff, 0xffbfa7fbfd3fd7e9, 0xffff5555ffff5555]), 0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffc7, 0xffc7ffc7ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x8e31ffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff00ffffffffff])]
def kmGroup4 : Array Nat := #[0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffff8f, 0xffffffffffffffff, 0xffffffcef3efffff, 0xffffffffffffffff, 0xffffffef3ffbcfff, 0xffffffffffffffff, 0xfffffffffffff7f9, 0xffffff55ffffff55]), 0x0, 0x0, 0x0, 0x0, 0x0, (packHex [0x47f9f, 0xffffffffffffffff, 0xfffffffffffffff9, 0xe3f9e3f7ffffffff, 0xffffffffffffffbf, 0x9f7f3effffffffff, 0xfffffffffffffdcf, 0x75fc7fffffffffff, 0xffffffffffffffff, 0xffffff00ffffff]), (packHex [0x4ffbf, 0xffffffffffffffff, 0xfffffffffffffff9, 0xeff9efffffffffff, 0xffffffffffffffbf, 0x9f7f3fffffffffff, 0xfffffffffffffdcf, 0xffffffffffffffff, 0xffffffffffffffff, 0xaaffffffaaffffff]), (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffff847, 0x1ffc8ff8fc8fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xdfffc3efff47ffff, 0xfffda7ffcd3fff69, 0xffffffff55555555]), 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x1ffcdffffcdfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe3ffffc7ffff, 0xffffffffedbfffff, 0xfffffffff5f5f5f5])]
def kmGroup5 : Array Nat := #[0x0, (packHex [0x7ffff, 0xfffffa924fffffff, 0xfe9527fffe8a4eff, 0xfffcc49e6627fffd, 0xffa7fa7fca4fffff, 0xffda97ffda97ffde, 0xd7fb7ffffda66f67, 0xf7ffffded4b7b535, 0x7fffffb53abdacd5, 0x3333333333333333]), (packHex [0x7ffff, 0xfffffadb7fffffff, 0xfe9fbffffe9f7fff, 0xfffceefe77bfffff, 0xffbffbffffffffff, 0xffda9fffda9ffffe, 0xd7ffffffffffff67, 0xffffffffffffb535, 0xffffffffffffffff, 0xbbbbbbbbbbbbbbbb]), 0x0, 0x0, (packHex [0x7ffff, 0xfffffbb6dfffffff, 0xfef56ffffffffeff, 0xfffdd5bffffffffd, 0xffefffffdadfffff, 0xffdbb7ffffffffdf, 0xfffbfffffdb6efff, 0xf7fffffeddb7ffff, 0xffffffb77bbfffff, 0xf3f3f3f3f3f3f3f3]), 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xfffffeb6efffffff, 0xffffffffffaaeeff, 0xffffffff6e77fffd, 0xffffff7feaefffff, 0xffffffffded7ffdf, 0xffff7ffffde76fff, 0xffffffdef6b7ffff, 0xfffffffffffdeef5, 0xff33ff33ff33ff33]), 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff8ff8ff8fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffa7fffd3fffe9, 0xffffffffffff5555]), 0x0, 0x0, 0x0]
def kmGroup6 : Array Nat := #[0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffd5a7ffffcb4eff, 0xffffffffffffffff, 0xffa7fa7ffb4fffff, 0xffffffffffffffff, 0xd7fb7fffffa7efff, 0xfffffffffffff5f5, 0x7ffffff5fabfafd5, 0xffff3333ffff3333]), (packHex [0x47191, 0xfffffffffffffc46, 0x8c468c468ffffff9, 0xe319e237ffffffff, 0xf18d1fffffffffb8, 0x9f713ee3fffffffb, 0x8c21fffffffffdcf, 0x75c477fffffee263, 0xee263ee271ffffff, 0xff00ff00ff00ff]), (packHex [0x4f7b7, 0xfffffffffffffcdf, 0xbcdfbffffffffff9, 0xef79eeffffffffff, 0xf7bfffffffffffb9, 0x9f733ffffffffffb, 0x9ffffffffffffdcf, 0xfffffffffffee667, 0xffffffffffffffff, 0xaaffaaffaaffaaff]), (packHex [0x57bdb, 0xfffffffffffffd6e, 0xdffffd6edffffffb, 0xf3bffff7ffffffff, 0xfbfdbfffffffffba, 0xbffffeebffffffff, 0xfcbfffffffffffff, 0x7dd577ffffffffff, 0xeeaebfffffffffff, 0xccffccffccffccff]), 0x0, (packHex [0x67ddd, 0xffffffffffffffff, 0xfe76ee76efffffff, 0xfffdf3b7ffffffff, 0xffeddfffffffffff, 0xff79bef3ffffffff, 0xffe9ffffffffffff, 0xf5e677ffffffffff, 0xfffffef379ffffff, 0xf0fff0fff0fff0ff]), 0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xb27ffffffffffd8b, 0xfffffffffd87fbff, 0xffffffffffffffff, 0xffffffffffffffdb, 0x7fffffffb6ff7ffd, 0xb6ff6d9fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf0f0f0fffffffff]), (packHex [0x7ffff, 0xb6fffffffffffd9f, 0xfffffffffd9fffff, 0xffffffffffffffff, 0xffffffffffffffdb, 0x7fffffffb6fffffd, 0xb7ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xafafafafffffffff]), 0x0]
def kmGroup7 : Array Nat := #[0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffe49ff627fffd, 0xffa7fa7ffe4fffff, 0xffffffffffffffff, 0xffffffffffffffe7, 0xf7ffffdffcb7ff35, 0x7fffffff3abffcd5, 0xffffffff33333333]), (packHex [0x7ffff, 0xffffffffffffffc7, 0x8fc78fc78fffffff, 0xffffffffffffffff, 0xf18f1fffffffffff, 0xffffffffffffffff, 0x8e31ffffffffffff, 0xffffffffffffe3e3, 0xfe3e3fe3f1ffffff, 0xffff00ffffff00ff]), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup8 : Array Nat := #[0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffa7fa7fff4fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfffffffffffffff5, 0x7ffffffffabfffd5, 0xffffffffffff3333]), (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe31fe237ffffffff, 0xf18d1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffcf, 0x77fc77fffffffe63, 0xffe63ffe71ffffff, 0xffffffff00ff00ff]), 0x0, (packHex [0x7ffff, 0xb3cbffffffffffff, 0xfffffffffffffffa, 0x65fffffd32fd32ff, 0xffffffffffffffdf, 0xa7ffffffbf4f69ff, 0xfffffffffffffed2, 0x1fffff0fffffffff, 0xffffffffffffffff, 0xf0fffff0f0fffff]), (packHex [0x7ffff, 0xb7dfffffffffffff, 0xfffffffffffffffa, 0xeffffffd77ffffff, 0xffffffffffffffdf, 0xafffffffbf5fffff, 0xfffffffffffffed7, 0xffffffffffffffff, 0xffffffffffffffff, 0xafafffffafafffff]), (packHex [0x7ffff, 0xbbefffffffffffff, 0xfffffffffffffffb, 0x77fffffffffdbbff, 0xffffffffffffffdf, 0xb7ffffffffff6dff, 0xfffffffffffffffe, 0x5fffffffffffffff, 0xffffffffffffffff, 0xcfcfffffcfcfffff]), 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup9 : Array Nat := #[(packHex [0x7ffff, 0xf3fbffffffffffff, 0xffffffffffffffff, 0xffffffff3eff3eff, 0xffffffffffffffff, 0xffffffffbfcf79ff, 0xffffffffffffffff, 0xffffff4fffffffff, 0xffffffffffffffff, 0xff0fffffff0fffff]), (packHex [0x40fff, 0x81fff03ff81fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff87, 0xff0ffe1f0ffe1f0f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffff]), (packHex [0x4bfff, 0x97fff2ffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff8f, 0xff1fffff1fffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xaaaaffffffffffff]), (packHex [0x55fff, 0xabfffffffabfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffff97, 0xfffffe5ffffe5fff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xccccffffffffffff]), 0x0, (packHex [0x66fff, 0xfffff9bffcdfffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff4ffe9fffffff4f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf0f0ffffffffffff]), (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf18f1fffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffe3, 0xfffe3ffff1ffffff, 0xffffffffffff00ff]), 0x0, 0x0, (packHex [0x7ffff, 0xf1fffe3fff1fffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff8fff1f8f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00ffffffffffff]), 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup10 : Array Nat := #[0x0, 0x0, (packHex [0x7ffff, 0xb24a5ffffffffd8b, 0x97fffffffd872bfa, 0x252ffffd12951297, 0xf2fff952ffffffdb, 0x27ffffffb64f69fd, 0xb6ff6d947ffffed2, 0x1fffff0fffff6c8c, 0xf6c8cffffffb6a33, 0xf0f0f0f0f0f0f0f]), (packHex [0x7ffff, 0xb6defffffffffd9f, 0xbffffffffd9f7ffa, 0xef7ffffd77bfffff, 0xf7fffbffffffffdb, 0x2fffffffb65ffffd, 0xb7fffffffffffed7, 0xffffffffffff6cad, 0xffffffffffffffff, 0xafafafafafafafaf]), (packHex [0x7ffff, 0xbb6f7ffffffffdeb, 0xdffffffffffffbfb, 0x37bffffffffd9bdf, 0xfbffffdbffffffdb, 0xb7ffffffffff6dff, 0xfeffedd67ffffffe, 0x5fffffffffffffff, 0xf6ecefffffffffff, 0xcfcfcfcfcfcfcfcf]), 0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe5fffffff2fff2ff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffd3, 0x1fffff8fffffffff, 0xffffffffffffffff, 0xffffffff0f0fffff]), (packHex [0x7ffff, 0xf37bdfffffffffff, 0xffffffffffa7ebff, 0xffffffff1ef71ef7, 0xffffff5effffffff, 0xffffffffbecf79ff, 0xffff6f9c7fffffff, 0xffffff4fffffffff, 0xfffffffffffbee73, 0xff0fff0fff0fff0f]), (packHex [0x4007f, 0x803ff007f803fc01, 0xfc01fc01fc03fa9f, 0xffffffffffffffff, 0xffffffffffffff80, 0x7f00fe0100fe1f08, 0x421400ff003ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff]), (packHex [0x4b7ff, 0x96fff2dffffffc9f, 0xfc9ffffffc9fffff, 0xffffffffffffffff, 0xffffffffffffff89, 0x7f12ffff12fffff8, 0x97ffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xaaaaaaaaffffffff]), (packHex [0x55aff, 0xab7ffffffab7fd6b, 0xfffffd6bfffffbbf, 0xffffffffffffffff, 0xffffffffffffff92, 0xfffffe4bfffe5fff, 0xfcbfc94fffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xccccccccffffffff]), 0x0]
def kmGroup11 : Array Nat := #[(packHex [0x66d7f, 0xfffff9b7fcdbffff, 0xfe75fe75fffffedf, 0xffffffffffffffff, 0xffffffffffffffff, 0xff49fe93ffffff4f, 0xffe9fffff493ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf0f0f0f0ffffffff]), 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffcb, 0x97ffffffffc72bff, 0xffffffffffffffff, 0xf2fff952ffffffff, 0xffffffffffffffff, 0xb6ff7d9f7fffffff, 0xffffffffffffedec, 0xfedecfffffff6fb3, 0xffff0f0fffff0f0f]), (packHex [0x7ffff, 0xf13ffe27ff13ffff, 0xffffffffffa3fa9f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffff8eff1f8f, 0xffff638ff8e3ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff00ff00ffffffff]), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffc1, 0xffc1ffc1ffc3fa9f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x86317c0fff03ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffff0000ffffffff]), 0x0, 0x0]
def kmGroup12 : Array Nat := #[0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xe52ffffff297f297, 0xf2fff972ffffffff, 0xffffffffffffffff, 0xffffffffffffffd3, 0x1fffff8ffffffe8c, 0xffe8cffffffffa33, 0xffffffff0f0f0f0f]), 0x0, (packHex [0x40f8f, 0x81c1f038f81c7fff, 0xfffffffffffffff8, 0x60f861f4307c307d, 0x3fffffffffffff87, 0x870f0e1f0f0e010f, 0xfffffffffffffc02, 0x143c0f08781fffff, 0xffffffffffffffff, 0xffff0000ffff]), (packHex [0x4bfbf, 0x97dff2fbffffffff, 0xfffffffffffffff8, 0xeff8effc77ffffff, 0xffffffffffffff8f, 0x8f1f1fff1f1fffff, 0xfffffffffffffc47, 0xffffffffffffffff, 0xffffffffffffffff, 0xaaaaffffaaaaffff]), (packHex [0x55fdf, 0xabe7fffffabeffff, 0xfffffffffffffffb, 0x73fffff7fffdb9ff, 0x7fffffffffffff97, 0xb7fffe5ffffe4dff, 0xfffffffffffffffe, 0x5cbd4fffffffffff, 0xffffffffffffffff, 0xccccffffccccffff]), 0x0, (packHex [0x66fcf, 0xfffff9bcfcde7fff, 0xffffffffffffffff, 0xfffdf1f7fffffffd, 0x3fffffffffffffff, 0xff4fbe9fffffff4f, 0xffffffffffffffff, 0xf53e6ffa7d9fffff, 0xffffffffffffffff, 0xf0f0fffff0f0ffff]), 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xf1f9fe3eff1f7fff, 0xffffffffffffffff, 0xffffffff3e7f3e7d, 0xbfffffffffffffff, 0xffffffff8fcf198f, 0xffffffffffffffff, 0xffffff4c7e1fffff, 0xffffffffffffffff, 0xff00ffffff00ffff])]
def kmGroup13 : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, (packHex [0x7ffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xf2fff972ffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffec, 0xfffecfffffffffb3, 0xffffffffffff0f0f]), 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]
def kmGroup14 : Array Nat := #[0x0]
def kmAll : Array (Array Nat) := #[kmGroup0, kmGroup1, kmGroup2, kmGroup3, kmGroup4, kmGroup5, kmGroup6, kmGroup7, kmGroup8, kmGroup9, kmGroup10, kmGroup11, kmGroup12, kmGroup13, kmGroup14]
def kz (Z : Nat) : Nat := let h := (Z % 64 + 38*(Z / 64)) % 211; (kmAll[h/15]?.getD #[])[h%15]?.getD 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 51
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_49373.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_49373.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15)
    (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 15 && (List.range L).all (fun t => mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
def cut0 : List (ℕ × ℕ) := []
lemma bounds0 : ∀ e ∈ cut0, Imp [] e.1 e.2 := by simp [cut0]
def face1part0 : List (ℕ × ℕ) := [(88,4), (100,4), (112,4), (176,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part0Test : face1part0.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part0Bound : ∀ e ∈ face1part0, Imp [] e.1 e.2 := okAll face1part0Test bounds0
def face1part1 : List (ℕ × ℕ) := [(304,4), (560,4), (1153,4), (1281,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part1Test : face1part1.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part1Bound : ∀ e ∈ face1part1, Imp [] e.1 e.2 := okAll face1part1Test bounds0
def face1part2 : List (ℕ × ℕ) := [(1282,4), (1288,4), (1312,4), (1537,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part2Test : face1part2.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part2Bound : ∀ e ∈ face1part2, Imp [] e.1 e.2 := okAll face1part2Test bounds0
def face1part3 : List (ℕ × ℕ) := [(2177,4), (2305,4), (2561,4), (2562,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part3Test : face1part3.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part3Bound : ∀ e ∈ face1part3, Imp [] e.1 e.2 := okAll face1part3Test bounds0
def face1part4 : List (ℕ × ℕ) := [(2564,4), (2576,4), (3073,4), (3074,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part4Test : face1part4.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part4Bound : ∀ e ∈ face1part4, Imp [] e.1 e.2 := okAll face1part4Test bounds0
def face1part5 : List (ℕ × ℕ) := [(3076,4), (3080,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face1part5Test : face1part5.all (fun e => okE [] (pr cut0 e.1) e) = true := by decide +kernel
lemma face1part5Bound : ∀ e ∈ face1part5, Imp [] e.1 e.2 := okAll face1part5Test bounds0
def cut1 := ((face1part0 ++ (face1part1 ++ face1part2)) ++ (face1part3 ++ (face1part4 ++ face1part5))) ++ cut0
lemma bounds1 : ∀ e ∈ cut1, Imp [] e.1 e.2 := apI (apI (apI face1part0Bound (apI face1part1Bound face1part2Bound)) (apI face1part3Bound (apI face1part4Bound face1part5Bound))) bounds0
def face2part0 : List (ℕ × ℕ) := [(24,5), (36,5), (48,7), (66,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part0Test : face2part0.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part0Bound : ∀ e ∈ face2part0, Imp [] e.1 e.2 := okAll face2part0Test bounds1
def face2part1 : List (ℕ × ℕ) := [(68,5), (72,5), (80,5), (96,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part1Test : face2part1.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part1Bound : ∀ e ∈ face2part1, Imp [] e.1 e.2 := okAll face2part1Test bounds1
def face2part2 : List (ℕ × ℕ) := [(129,5), (132,6), (136,6), (144,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part2Test : face2part2.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part2Bound : ∀ e ∈ face2part2, Imp [] e.1 e.2 := okAll face2part2Test bounds1
def face2part3 : List (ℕ × ℕ) := [(160,5), (257,5), (258,5), (264,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part3Test : face2part3.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part3Bound : ∀ e ∈ face2part3, Imp [] e.1 e.2 := okAll face2part3Test bounds1
def face2part4 : List (ℕ × ℕ) := [(272,5), (288,4), (513,5), (514,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part4Test : face2part4.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part4Bound : ∀ e ∈ face2part4, Imp [] e.1 e.2 := okAll face2part4Test bounds1
def face2part5 : List (ℕ × ℕ) := [(516,5), (528,4), (544,5), (1025,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part5Test : face2part5.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part5Bound : ∀ e ∈ face2part5, Imp [] e.1 e.2 := okAll face2part5Test bounds1
def face2part6 : List (ℕ × ℕ) := [(1026,5), (1028,5), (1032,5), (1056,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part6Test : face2part6.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part6Bound : ∀ e ∈ face2part6, Imp [] e.1 e.2 := okAll face2part6Test bounds1
def face2part7 : List (ℕ × ℕ) := [(1152,5), (1280,7), (1536,5), (2049,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part7Test : face2part7.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part7Bound : ∀ e ∈ face2part7, Imp [] e.1 e.2 := okAll face2part7Test bounds1
def face2part8 : List (ℕ × ℕ) := [(2050,5), (2052,5), (2056,5), (2064,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part8Test : face2part8.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part8Bound : ∀ e ∈ face2part8, Imp [] e.1 e.2 := okAll face2part8Test bounds1
def face2part9 : List (ℕ × ℕ) := [(2176,5), (2304,5), (2560,7), (3072,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face2part9Test : face2part9.all (fun e => okE [] (pr cut1 e.1) e) = true := by decide +kernel
lemma face2part9Bound : ∀ e ∈ face2part9, Imp [] e.1 e.2 := okAll face2part9Test bounds1
def cut2 := (((face2part0 ++ face2part1) ++ (face2part2 ++ (face2part3 ++ face2part4))) ++ ((face2part5 ++ face2part6) ++ (face2part7 ++ (face2part8 ++ face2part9)))) ++ cut1
lemma bounds2 : ∀ e ∈ cut2, Imp [] e.1 e.2 := apI (apI (apI (apI face2part0Bound face2part1Bound) (apI face2part2Bound (apI face2part3Bound face2part4Bound))) (apI (apI face2part5Bound face2part6Bound) (apI face2part7Bound (apI face2part8Bound face2part9Bound)))) bounds1
def face3part0 : List (ℕ × ℕ) := [(1,8), (2,7), (4,8), (8,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part0Test : face3part0.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part0Bound : ∀ e ∈ face3part0, Imp [] e.1 e.2 := okAll face3part0Test bounds2
def face3part1 : List (ℕ × ℕ) := [(16,8), (32,8), (64,7), (128,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part1Test : face3part1.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part1Bound : ∀ e ∈ face3part1, Imp [] e.1 e.2 := okAll face3part1Test bounds2
def face3part2 : List (ℕ × ℕ) := [(256,8), (512,8), (1024,10), (2048,10)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma face3part2Test : face3part2.all (fun e => okE [] (pr cut2 e.1) e) = true := by decide +kernel
lemma face3part2Bound : ∀ e ∈ face3part2, Imp [] e.1 e.2 := okAll face3part2Test bounds2
def cut3 := (face3part0 ++ (face3part1 ++ face3part2)) ++ cut2
lemma bounds3 : ∀ e ∈ cut3, Imp [] e.1 e.2 := apI (apI face3part0Bound (apI face3part1Bound face3part2Bound)) bounds2
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma minimumInputLive {Z q : ℕ}
    (h0 : tz Z ≠ 0) (h1 : tz Z ≠ mz Z)
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] Z ∧
      Live Z0 (mz Z) (tz Z) k t S ∧
      ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := by
  classical
  have hex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := ⟨q,hs⟩
  obtain ⟨k,hk,t,S,hS,hl⟩ := (Nat.find_spec hex).live
  have heq := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
    fun j hj => Nat.find_min hex (by omega)
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl,fun j hj h => lower j hj (h.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨hz,ho⟩ := hm.proper hT h0 h1 hbd
  refine ⟨k, hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
  intro x hx
  rcases hS hx with h | h
  · exact h
  · simp at h; rcases h with rfl | rfl
    · exact absurd hx hz
    · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_49373.X → L_meta_49373.X → Bool) → List L_meta_49373.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_49373.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_49373.X → L_meta_49373.X → Bool) → List L_meta_49373.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_49373.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_49373.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_49373.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx)
      · exact hS hx
      · exact Or.inr hx
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 15) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 15) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simpa using chk

lemma addGrades {t : ℕ} {before group : List (ℕ × ℕ)}
    (lower : ∀ e ∈ group, Imp [] e.1 e.2)
    (prior : ∀ e ∈ before, HasGrade t (gradedRow t e))
    (checks : group.all (gradeTest t before) = true) :
    ∀ e ∈ group, HasGrade t (gradedRow t e) :=
  fun e he => checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)

lemma joinGrades {t : ℕ} {a b : List (ℕ × ℕ)}
    (h1 : ∀ e ∈ a, HasGrade t (gradedRow t e))
    (h2 : ∀ e ∈ b, HasGrade t (gradedRow t e)) :
    ∀ e ∈ a ++ b, HasGrade t (gradedRow t e) :=
  fun e he => (List.mem_append.1 he).elim (h1 e) (h2 e)

lemma gradeWeak {z h t : ℕ} (floor : Imp [] z h) : HasGrade t (z,h-t) := by
  intro q u hu hq st
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
  change q < h-t+u at hq
  have huq := st.signCount
  obtain ⟨k,v,S,hk,_,_,hS,hl⟩ := st.liveCount
  exact floor k (by omega) (hl.sol.mono le_rfl hS)
namespace BinarySearch
noncomputable section
def unaryCase (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v : List W) (a : W) : Bool := (Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))
lemma choiceFold {α} (P : α → Bool) (xs : List α) :
    List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec ih true (P a)) xs = xs.any P := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change Bool.rec _ true (P a) = (P a || xs.any P); rw [ih]; cases P a <;> rfl
lemma unaryAny (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) :
    nots f m g e n z q v r = r.any (unaryCase f m g e n z q v) := choiceFold _ _
lemma unarySplit {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) :
    nots f m g e n z q v (r.filter U) =
    (nots f m g e n z q v (r.filter A) || nots f m g e n z q v (r.filter B)) := by
  apply Bool.eq_iff_iff.2
  simp only [unaryAny,List.any_eq_true,List.mem_filter,Bool.or_eq_true]
  constructor
  · rintro ⟨w,⟨hm,hu⟩,hp⟩
    rw [h,Bool.or_eq_true] at hu
    exact hu.elim (fun ha => Or.inl ⟨w,⟨hm,ha⟩,hp⟩) (fun hb => Or.inr ⟨w,⟨hm,hb⟩,hp⟩)
  · rintro (⟨w,⟨hw,ha⟩,hp⟩ | ⟨w,⟨hw,hb⟩,hp⟩)
    · exact ⟨w,⟨hw,by simp [h,ha]⟩,hp⟩
    · exact ⟨w,⟨hw,by simp [h,hb]⟩,hp⟩

lemma combineChoice (flag a b c d : Bool) :
    (Bool.rec (motive := fun _ => Bool) a b flag || Bool.rec (motive := fun _ => Bool) c d flag) =
    Bool.rec (motive := fun _ => Bool) (a||c) (b||d) flag := by cases flag <;> rfl
lemma testUnion (d : Bool) (l e : Nat) (v : List W) (F G : Nat → Bool) :
    (tst d l e v F || tst d l e v G) = tst d l e v (fun y => F y || G y) := by
  simp only [tst,combineChoice,Bool.or_self]
def sliceMove (U : W → Bool) (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v (v.filter U))) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
lemma sliceMove_all (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    sliceMove (fun _ => true) F l m g k t z v y = mv F l m g k t z v y := by
  simp only [sliceMove,mv,List.filter_true]
lemma sliceMove_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) :
    (sliceMove A F l m g k t z v y || sliceMove B F l m g k t z v y) =
    sliceMove U F l m g k t z v y := by
  cases t <;> simp only [sliceMove,prd,combineChoice,Bool.or_self,←unarySplit h]
def sliceTop (U : W → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (sliceMove U (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def sliceStart (U : W → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => sliceTop U l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
lemma sliceTop_all (l m g K H ph k t z : ℕ) (v : List W) :
    sliceTop (fun _ => true) l m g K H ph k t z v = topC l m g K H ph k t z v := by
  simp only [sliceTop,topC,sliceMove_all]
lemma sliceTop_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g K H ph k t z : ℕ) (v : List W) :
    (sliceTop A l m g K H ph k t z v || sliceTop B l m g K H ph k t z v) =
    sliceTop U l m g K H ph k t z v := by
  simp only [sliceTop,combineChoice,testUnion,Bool.or_self,sliceMove_union h]
lemma sliceStart_all (l m g B K t p H ph : ℕ) (v : List W) :
    sliceStart (fun _ => true) l m g B K t p H ph v = startv l m g B K t p H ph v := by
  simp only [sliceStart,startv,sliceTop_all]
lemma sliceStart_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g b K t p H ph : ℕ) (v : List W) :
    (sliceStart A l m g b K t p H ph v || sliceStart B l m g b K t p H ph v) =
    sliceStart U l m g b K t p H ph v := by
  simp only [sliceStart,child,st_eq,combineChoice,Bool.or_self,sliceTop_union h]
lemma sub_step (d : Bool) (l c : ℕ) (w : W) (v : List W) (h : List W → Bool) :
    anySub d l (w :: v) c h =
      (anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) ||
      (Nat.beq (Nat.lor c (cov d l v)) l && anySub d l v c h)) := by
  change Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l))
    true (anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r))) = _
  cases e : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) <;>
    cases f : Nat.beq (Nat.lor c (cov d l v)) l <;> rfl
lemma or_and_merge (a b c d e : Bool) :
    ((a || (e && b)) || (c || (e && d))) = ((a || c) || (e && (b || d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
lemma subUnion (d : Bool) (l : ℕ) (v : List W) : ∀ c (F G : List W → Bool),
    (anySub d l v c F || anySub d l v c G) =
    anySub d l v c (fun r => F r || G r) := by
  induction v with
  | nil => intro c F G; rfl
  | cons w r ih =>
    intro c F G
    simp only [sub_step,or_and_merge,ih]

noncomputable def sliceCheck (U : W → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => sliceStart U l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma sliceCheck_all (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    sliceCheck (fun _ => true) E Q Z K t H ph = chk E Q Z K t H ph := by
  simp only [sliceCheck,chk,frc_eq,st_eq,sliceStart_all]
lemma sliceCheck_union {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    (sliceCheck A E Q Z K t H ph || sliceCheck B E Q Z K t H ph) =
    sliceCheck U E Q Z K t H ph := by
  simp only [sliceCheck,frc_eq,st_eq,subUnion,sliceStart_union h]
def unaryCode (w : W) := (w.s % 137) % 6
def unaryBucket (k : ℕ) (w : W) : Bool := (unaryCode w == k)
lemma sliceJoin {U A B : W → Bool} (h : ∀ w, U w = (A w || B w))
    {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (hA : sliceCheck A E Q Z K t H ph = false) (hB : sliceCheck B E Q Z K t H ph = false) :
    sliceCheck U E Q Z K t H ph = false := by rw [←sliceCheck_union h,hA,hB]; rfl
lemma allUnaryBuckets (w : W) : true = ((unaryBucket 0 w || (unaryBucket 1 w || unaryBucket 2 w)) || (unaryBucket 3 w || (unaryBucket 4 w || unaryBucket 5 w))) := by
  have cap : unaryCode w < 6 := Nat.mod_lt _ (by decide)
  unfold unaryBucket
  generalize eq : unaryCode w = j at cap ⊢
  interval_cases j <;> decide
end
end BinarySearch

namespace BinarySearch
noncomputable section
def binaryPair (P : Bool → Bool) (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  (P false && h a.w c.w (Nat.xor (Nat.land a.u c.s) a.u) (Nat.xor (Nat.land c.u a.s) c.u)
    (Nat.land a.s c.s) (Nat.lor a.w.a c.w.a) (Nat.land a.w.b c.w.b)) ||
  (P true && h a.w c.w (Nat.land a.u c.q) (Nat.land c.u a.q)
    (Nat.lor a.s c.s) (Nat.land a.w.a c.w.a) (Nat.lor a.w.b c.w.b))
lemma choose_true (a b : Bool) : Bool.rec (motive := fun _ => Bool) a true b = (b || a) := by cases b <;> rfl
lemma binaryPair_all (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) :
    binaryPair (fun _ => true) h a c = pair h a c := by
  cases a; cases c; simp only [pair,binaryPair,Bool.true_and,choose_true]
lemma bool_dist4 (a b c d x y : Bool) :
    (((a && x) || (b && y)) || ((c && x) || (d && y))) =
    (((a || c) && x) || ((b || d) && y)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> rfl
lemma binaryPair_union {U A B : Bool → Bool} (u : ∀ d, U d = (A d || B d))
    (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) :
    (binaryPair A h a c || binaryPair B h a c) = binaryPair U h a c := by
  simp only [binaryPair,u,bool_dist4]
lemma scanUnion (p q : X → Bool) (xs : List X) :
    (scan p xs || scan q xs) = scan (fun x => p x || q x) xs := by
  have asAny (f : X → Bool) : scan f xs = xs.any f := choiceFold f xs
  apply Bool.eq_iff_iff.2
  simp only [asAny,Bool.or_eq_true,List.any_eq_true]
  constructor
  · rintro (⟨w,hw,h⟩ | ⟨w,hw,h⟩)
    · exact ⟨w,hw,Or.inl h⟩
    · exact ⟨w,hw,Or.inr h⟩
  · rintro ⟨w,hw,h | h⟩
    · exact Or.inl ⟨w,hw,h⟩
    · exact Or.inr ⟨w,hw,h⟩
lemma pairsCStep (H : ℕ) (f : X → X → Bool) (a : X) (r : List X) :
    pairsC H f (a :: r) = (scan (fun x =>
      Bool.rec (motive := fun _ => Bool) false (f a x) (hb H (Nat.add a.s x.s))) r || pairsC H f r) := by
  exact choose_true _ _
lemma disj_shuffle (a b c d : Bool) : ((a||b)||(c||d)) = ((a||c)||(b||d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
lemma pairsUnion (H : ℕ) (f g : X → X → Bool) (xs : List X) :
    (pairsC H f xs || pairsC H g xs) = pairsC H (fun a b => f a b || g a b) xs := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    simp only [pairsCStep]
    rw [disj_shuffle,scanUnion,ih]
    simp only [combineChoice,Bool.or_self]
def binaryNode (P : Bool → Bool) (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (binaryPair P (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (binaryPair P (f1 h)) xs) (go (binaryPair P (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
lemma binaryNode_all (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W)
    (go : (X → X → Bool) → List X → Bool) :
    binaryNode (fun _ => true) f d l m g e n z v go = node f d l m g e n z v go := by
  have eq (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) :
      binaryPair (fun _ => true) h = pair h := funext₂ (binaryPair_all h)
  simp only [binaryNode,node,eq]
lemma binaryNode_union {U A B : Bool → Bool} (u : ∀ d, U d = (A d || B d))
    (f : ℕ → List W → Bool) (d : Bool) (l m g e n z H : ℕ) (v : List W) :
    (binaryNode A f d l m g e n z v (fun h xs => pairsC H h (fs xs)) ||
     binaryNode B f d l m g e n z v (fun h xs => pairsC H h (fs xs))) =
     binaryNode U f d l m g e n z v (fun h xs => pairsC H h (fs xs)) := by
  simp only [binaryNode,combineChoice,pairsUnion,binaryPair_union u]
def binaryTop (P : Bool → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (binaryNode P (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def binaryStart (P : Bool → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => binaryTop P l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def binaryCheck (P : Bool → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun cuts => (fun g => (fun B => (fun p =>
    frc (avl cuts m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => binaryStart P l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma binaryTop_all (l m g K H ph k t z : ℕ) (v : List W) :
    binaryTop (fun _ => true) l m g K H ph k t z v = topC l m g K H ph k t z v := by
  simp only [binaryTop,topC,binaryNode_all]
lemma orFlag (x a b : Bool) :
    (Bool.rec (motive := fun _ => Bool) x true a || Bool.rec (motive := fun _ => Bool) x true b) =
    Bool.rec (motive := fun _ => Bool) x true (a||b) := by cases a <;> cases b <;> cases x <;> rfl
lemma binaryTop_union {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g K H ph k t z : ℕ) (v : List W) :
    (binaryTop A l m g K H ph k t z v || binaryTop B l m g K H ph k t z v) =
    binaryTop U l m g K H ph k t z v := by
  simp only [binaryTop,combineChoice,testUnion,Bool.or_self,orFlag,binaryNode_union h]
lemma binaryStart_all (l m g B K t p H ph : ℕ) (v : List W) :
    binaryStart (fun _ => true) l m g B K t p H ph v = startv l m g B K t p H ph v := by
  simp only [binaryStart,startv,binaryTop_all]
lemma binaryStart_union {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w))
    (l m g b K t p H ph : ℕ) (v : List W) :
    (binaryStart A l m g b K t p H ph v || binaryStart B l m g b K t p H ph v) =
    binaryStart U l m g b K t p H ph v := by
  simp only [binaryStart,child,st_eq,combineChoice,Bool.or_self,binaryTop_union h]
lemma binaryCheck_all (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    binaryCheck (fun _ => true) E Q Z K t H ph = chk E Q Z K t H ph := by
  simp only [binaryCheck,chk,frc_eq,st_eq,binaryStart_all]
lemma binaryCheck_union {U A B : Bool → Bool} (h : ∀ w, U w = (A w || B w))
    (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) :
    (binaryCheck A E Q Z K t H ph || binaryCheck B E Q Z K t H ph) =
    binaryCheck U E Q Z K t H ph := by
  simp only [binaryCheck,frc_eq,st_eq,subUnion,binaryStart_union h]
lemma binaryJoin {E Q : List (ℕ × ℕ)} {Z K t H ph : ℕ}
    (ha : binaryCheck (!·) E Q Z K t H ph = false)
    (ho : binaryCheck id E Q Z K t H ph = false) :
    chk E Q Z K t H ph = false := by
  have both (x : Bool) : true = ((!x) || id x) := by cases x <;> rfl
  rw [←binaryCheck_all,←binaryCheck_union both,ha,ho]; rfl
end
end BinarySearch

namespace InversionFree
def bitsAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: is, x => Nat.bit (x.testBit i) (bitsAt is x)

lemma bitsAt_zero (is : List ℕ) : bitsAt is 0 = 0 := by
  induction is with
  | nil => simp [bitsAt,op]
  | cons i is ih => simp [bitsAt, ih, Nat.bit]

lemma bitsAt_xor (is : List ℕ) (a b : ℕ) : bitsAt is (a ^^^ b) = bitsAt is a ^^^ bitsAt is b := by
  induction is with
  | nil => simp [bitsAt,op]
  | cons i is ih => simp only [bitsAt, Nat.testBit_xor, Nat.xor_bit, ih]

lemma bitsAt_op (is : List ℕ) (d : Bool) (a b : ℕ) : bitsAt is (op d a b) = op d (bitsAt is a) (bitsAt is b) := by
  cases d <;> induction is with
  | nil => simp [bitsAt,op]
  | cons i is ih =>
      simp only [op, Bool.cond_false, Bool.cond_true, bitsAt, Nat.land_bit, Nat.lor_bit,
        Nat.testBit_and, Nat.testBit_or] at ih ⊢
      rw [ih]

def wireOptions (ws : List ℕ) : List ℕ :=
  ws.flatMap (fun a => ws.flatMap (fun b => [a &&& b, a ||| b]))

lemma mem_wireOptions {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (d : Bool) :
    op d a b ∈ wireOptions ws := by
  rw [wireOptions, List.mem_flatMap]
  refine ⟨a,ha, List.mem_flatMap.2 ⟨b,hb,?_⟩⟩
  cases d <;> simp [op]

def InvClosed (m : ℕ) (S : List ℕ) : Prop := ∀ x ∈ S, x ^^^ m ∈ S

lemma closed_extend {m : ℕ} {S : List ℕ} (cl : InvClosed m S) (y : ℕ) :
    InvClosed m (y :: (y ^^^ m) :: S) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · simp
  rcases List.mem_cons.1 hx with rfl | hx
  · simp [Nat.xor_assoc]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cl x hx))

def winPair (m T a b : ℕ) : Bool :=
  (a &&& b == T) || (a ||| b == T) || (a &&& b == T ^^^ m) || (a ||| b == T ^^^ m)

def oneMore (m T : ℕ) (S : List ℕ) : Bool :=
  S.any fun a => S.any fun b => winPair m T a b

lemma oneMore_hit {m T a b : ℕ} {S : List ℕ} (ha : a ∈ S) (hb : b ∈ S) (d : Bool)
    (hit : op d a b = T ∨ op d a b ^^^ m = T) : oneMore m T S = true := by
  have eq : op d a b = T ∨ op d a b = T ^^^ m := hit.imp_right fun h => by simp [← h]
  unfold oneMore
  refine List.any_eq_true.2 ⟨a,ha,List.any_eq_true.2 ⟨b,hb,?_⟩⟩
  rcases eq with eq | eq <;> cases d <;> simp_all [op,winPair]

def cleanWire (m y : ℕ) : ℕ := min y (y ^^^ m)
lemma cleanWire_cases (m y : ℕ) : cleanWire m y = y ∨ cleanWire m y = y ^^^ m := by
  unfold cleanWire
  rw [Nat.min_def]
  split <;> simp

def cleanOptions (m : ℕ) (S : List ℕ) :=
  ((wireOptions S).map (cleanWire m)).eraseDups

lemma cleanInOptions {m a b : ℕ} {S : List ℕ} (ha : a ∈ S) (hb : b ∈ S) (d : Bool) :
  cleanWire m (op d a b) ∈ cleanOptions m S := by
  simp only [cleanOptions,List.mem_eraseDups,List.mem_map]
  exact ⟨_,mem_wireOptions ha hb d,rfl⟩

def shortScan (m T : ℕ) : ℕ → List ℕ → Bool
  | 0, S => S.contains T
  | 1, S => S.contains T || oneMore m T S
  | k+2, S => S.contains T || (cleanOptions m S).any (fun y =>
      !S.contains y && shortScan m T (k+1) (y :: (y ^^^ m) :: S))

lemma shortScan_mem {m T : ℕ} {S : List ℕ} (h : T ∈ S) (k : ℕ) : shortScan m T k S = true := by
  cases k with
  | zero => simp [shortScan,h]
  | succ k => cases k <;> simp [shortScan,h]

lemma clean_covered {m y : ℕ} {S : List ℕ} (cl : InvClosed m S)
    (h : cleanWire m y ∈ S) : y ∈ S := by
  rcases cleanWire_cases m y with e | e <;> rw [e] at h
  · exact h
  · simpa using cl _ h

lemma clean_ext_mem (m y : ℕ) (S : List ℕ) :
    y ∈ cleanWire m y :: (cleanWire m y ^^^ m) :: S := by
  rcases cleanWire_cases m y with h | h <;> simp [h]

lemma Steps.projectShort {m T q u A} (st : Steps m T q u A) (rows : List ℕ) :
    ∀ (S : List ℕ) (k : ℕ), InvClosed (bitsAt rows m) S →
      (∀ x ∈ A, bitsAt rows x ∈ S) → q ≤ k + u → shortScan (bitsAt rows m) (bitsAt rows T) k S = true := by
  induction st with
  | done h => intro S k _ cover _; exact shortScan_mem (cover _ h) k
  | @un q u A a ha h ih =>
    intro S k cl cover cap
    apply ih S k cl _ (by omega)
    intro x hx
    rcases hx with rfl | hx
    · rw [bitsAt_xor]; exact cl _ (cover a ha)
    · exact cover _ hx
  | @bi q u A d a b ha hb h ih =>
    intro S k cl cover cap
    let mask := bitsAt rows m
    let v := op d (bitsAt rows a) (bitsAt rows b)
    let y := cleanWire mask v
    have ev : bitsAt rows (op d a b) = v := bitsAt_op _ _ _ _
    by_cases used : y ∈ S
    · apply ih S k cl _ (by omega)
      intro x hx
      rcases hx with rfl | hx
      · rw [ev]; exact clean_covered cl used
      · exact cover _ hx
    · have sign := h.signCount
      have cov : ∀ x ∈ insert (op d a b) A, bitsAt rows x ∈ y :: (y ^^^ mask) :: S := by
        intro x hx
        rcases hx with rfl | hx
        · rw [ev]; exact clean_ext_mem _ _ _
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (cover x hx))
      cases k with
      | zero => omega
      | succ k =>
        have child := ih _ k (closed_extend cl y) cov (by omega)
        cases k with
        | zero =>
          simp only [shortScan,List.contains_iff_mem,List.mem_cons] at child
          simp only [shortScan,Bool.or_eq_true,List.contains_iff_mem]
          rcases child with e | e | e
          · right; apply oneMore_hit (cover _ ha) (cover _ hb) d
            rcases cleanWire_cases mask v with ee | ee <;> dsimp [y] at e <;> rw [ee] at e
            · exact Or.inl e.symm
            · exact Or.inr e.symm
          · right; apply oneMore_hit (cover _ ha) (cover _ hb) d
            rcases cleanWire_cases mask v with ee | ee <;> dsimp [y] at e <;> rw [ee] at e
            · exact Or.inr e.symm
            · exact Or.inl (by simpa [v,mask] using e.symm)
          · exact Or.inl e
        | succ k =>
          simp only [shortScan,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
          exact Or.inr ⟨y,cleanInOptions (cover _ ha) (cover _ hb) d, by simpa using used,child⟩

lemma shortScan_split {m T k : ℕ} {S cover : List ℕ} (hT : T ∉ S)
    (hc : (cleanOptions m S).all (fun y => S.contains y || cover.contains y) = true)
    (reject : ∀ y ∈ cover, shortScan m T (k+1) (y :: (y ^^^ m) :: S) = false) :
    shortScan m T (k+2) S = false := by
  simp only [shortScan, Bool.or_eq_false_iff, List.any_eq_false]
  constructor
  · simpa using hT
  · intro y hy hnew
    have cases := List.all_eq_true.1 hc y hy
    simp only [Bool.or_eq_true, List.contains_iff_mem] at cases
    rcases cases with old | h
    · simp [old] at hnew
    · simp [reject y h] at hnew

def smallBank : List Nat := [0, 255, 170, 85, 204, 51, 240, 15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first0 : shortScan 255 23 2 (3 :: (3 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first1 : shortScan 255 23 2 (5 :: (5 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first2 : shortScan 255 23 2 (10 :: (10 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first3 : shortScan 255 23 2 (12 :: (12 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first4 : shortScan 255 23 2 (17 :: (17 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first5 : shortScan 255 23 2 (34 :: (34 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first6 : shortScan 255 23 2 (48 :: (48 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first7 : shortScan 255 23 2 (63 :: (63 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first8 : shortScan 255 23 2 (68 :: (68 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first9 : shortScan 255 23 2 (80 :: (80 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first10 : shortScan 255 23 2 (95 :: (95 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma first11 : shortScan 255 23 2 (119 :: (119 ^^^ 255) :: smallBank) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem forbidsMajority : shortScan 255 23 3 smallBank = false := by
  apply shortScan_split (cover := [3, 5, 10, 12, 17, 34, 48, 63, 68, 80, 95, 119]) (by decide +kernel) (by decide +kernel)
  intro y hy
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with h | h | h | h | h | h | h | h | h | h | h | h
  · subst y; exact first0
  · subst y; exact first1
  · subst y; exact first2
  · subst y; exact first3
  · subst y; exact first4
  · subst y; exact first5
  · subst y; exact first6
  · subst y; exact first7
  · subst y; exact first8
  · subst y; exact first9
  · subst y; exact first10
  · subst y; exact first11
def sampleOK (z : ℕ) (rows : List ℕ) : Bool :=
  (bitsAt rows (mz z) == 255) && (bitsAt rows (tz z) == 23) &&
  (rawL []).all (fun w => smallBank.contains (bitsAt rows (w &&& mz z)))

lemma majoritySampleGrade {z : ℕ} {rows : List ℕ} (check : sampleOK z rows = true) (t : ℕ) :
    HasGrade t (z,4) := by
  simp only [sampleOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at check
  obtain ⟨⟨hm,ht⟩,hw⟩ := check
  have fixed : smallBank.all (fun w => smallBank.contains (w ^^^ 255)) = true := by decide +kernel
  have cl : InvClosed (bitsAt rows (mz z)) smallBank := by
    rw [hm]
    intro x hx
    exact List.contains_iff_mem.1 (List.all_eq_true.1 fixed x hx)
  intro q u _ hq st
  change q < 4+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
  have cover : ∀ x ∈ C (mz z) (WZ [] z), bitsAt rows x ∈ smallBank := by
    intro x hx
    rcases hx with ⟨w,hw0,rfl⟩ | h
    · exact hw w hw0
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · rw [bitsAt_zero]; decide
      · rw [hm]; decide
  have done := Steps.projectShort st rows smallBank 3 cl cover (by omega)
  rw [hm,ht,forbidsMajority] at done
  contradiction

def minorPart0 : List (ℕ × List ℕ) := [(24, [39, 7, 35, 3, 37, 5, 33, 1]), (36, [27, 11, 19, 3, 25, 9, 17, 1]), (48, [15, 11, 13, 9, 14, 10, 12, 8]), (66, [61, 13, 53, 5, 57, 9, 49, 1]), (68, [27, 11, 19, 3, 25, 9, 17, 1]), (72, [55, 7, 51, 3, 53, 5, 49, 1]), (80, [15, 7, 11, 3, 13, 5, 9, 1]), (88, [39, 7, 35, 3, 37, 5, 33, 1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart0Ok : minorPart0.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart1 : List (ℕ × List ℕ) := [(96, [15, 7, 11, 3, 13, 5, 9, 1]), (100, [27, 11, 19, 3, 25, 9, 17, 1]), (112, [15, 7, 11, 3, 13, 5, 9, 1]), (129, [62, 46, 54, 38, 58, 42, 50, 34]), (132, [27, 11, 19, 3, 58, 42, 50, 34]), (136, [23, 7, 19, 3, 54, 38, 50, 34]), (144, [15, 7, 11, 3, 14, 6, 10, 2]), (160, [15, 7, 11, 3, 14, 6, 10, 2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart1Ok : minorPart1.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart2 : List (ℕ × List ℕ) := [(176, [15, 7, 11, 3, 14, 6, 10, 2]), (257, [62, 46, 54, 38, 60, 44, 52, 36]), (258, [61, 13, 53, 5, 60, 12, 52, 4]), (264, [55, 7, 53, 5, 54, 6, 52, 4]), (272, [15, 7, 13, 5, 14, 6, 12, 4]), (288, [15, 7, 13, 5, 14, 6, 12, 4]), (304, [15, 7, 13, 5, 14, 6, 12, 4]), (513, [62, 46, 58, 42, 60, 44, 56, 40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart2Ok : minorPart2.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart3 : List (ℕ × List ℕ) := [(514, [61, 45, 57, 41, 60, 44, 56, 40]), (516, [59, 43, 57, 41, 58, 42, 56, 40]), (528, [15, 11, 13, 9, 14, 10, 12, 8]), (544, [15, 11, 13, 9, 14, 10, 12, 8]), (560, [15, 11, 13, 9, 14, 10, 12, 8]), (1025, [62, 54, 58, 50, 60, 52, 56, 48]), (1026, [61, 53, 57, 49, 60, 52, 56, 48]), (1028, [59, 51, 57, 49, 58, 50, 56, 48])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart3Ok : minorPart3.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart4 : List (ℕ × List ℕ) := [(1032, [55, 51, 53, 49, 54, 50, 52, 48]), (1056, [31, 19, 29, 17, 30, 18, 28, 16]), (1152, [62, 30, 54, 22, 58, 26, 50, 18]), (1153, [62, 30, 54, 22, 58, 26, 50, 18]), (1280, [31, 23, 29, 21, 30, 22, 28, 20]), (1281, [62, 30, 54, 22, 60, 28, 52, 20]), (1282, [61, 29, 53, 21, 60, 28, 52, 20]), (1288, [55, 23, 53, 21, 54, 22, 52, 20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart4Ok : minorPart4.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart5 : List (ℕ × List ℕ) := [(1312, [31, 23, 29, 21, 30, 22, 28, 20]), (1536, [62, 30, 58, 26, 60, 28, 56, 24]), (1537, [62, 30, 58, 26, 60, 28, 56, 24]), (2049, [62, 54, 58, 50, 60, 52, 56, 48]), (2050, [61, 53, 57, 49, 60, 52, 56, 48]), (2052, [59, 51, 57, 49, 58, 50, 56, 48]), (2056, [55, 51, 53, 49, 54, 50, 52, 48]), (2064, [47, 43, 45, 41, 46, 42, 44, 40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart5Ok : minorPart5.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart6 : List (ℕ × List ℕ) := [(2176, [62, 46, 54, 38, 58, 42, 50, 34]), (2177, [62, 46, 54, 38, 58, 42, 50, 34]), (2304, [62, 46, 54, 38, 60, 44, 52, 36]), (2305, [62, 46, 54, 38, 60, 44, 52, 36]), (2560, [47, 43, 45, 41, 46, 42, 44, 40]), (2561, [62, 46, 58, 42, 60, 44, 56, 40]), (2562, [61, 45, 57, 41, 60, 44, 56, 40]), (2564, [59, 43, 57, 41, 58, 42, 56, 40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart6Ok : minorPart6.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorPart7 : List (ℕ × List ℕ) := [(2576, [47, 43, 45, 41, 46, 42, 44, 40]), (3072, [55, 51, 53, 49, 54, 50, 52, 48]), (3073, [62, 54, 58, 50, 60, 52, 56, 48]), (3074, [61, 53, 57, 49, 60, 52, 56, 48]), (3076, [59, 51, 57, 49, 58, 50, 56, 48]), (3080, [55, 51, 53, 49, 54, 50, 52, 48])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma minorPart7Ok : minorPart7.all (fun p => sampleOK p.1 p.2) = true := by decide +kernel
def minorRows := (((minorPart0 ++ minorPart1) ++ (minorPart2 ++ minorPart3)) ++ ((minorPart4 ++ minorPart5) ++ (minorPart6 ++ minorPart7)))
lemma minorRowsOk : minorRows.all (fun p => sampleOK p.1 p.2) = true := by
  simp only [minorRows,List.all_append,minorPart0Ok, minorPart1Ok, minorPart2Ok, minorPart3Ok, minorPart4Ok, minorPart5Ok, minorPart6Ok, minorPart7Ok, Bool.and_self]
def hasMinor (z : ℕ) : Bool := minorRows.any (fun p => p.1 == z)
lemma minorGrade {z : ℕ} (h : hasMinor z = true) (t : ℕ) : HasGrade t (z,4) := by
  obtain ⟨⟨f,rows⟩,hf,eq⟩ := List.any_eq_true.1 h
  have fe : f = z := beq_iff_eq.1 eq
  subst f
  exact majoritySampleGrade (List.all_eq_true.1 minorRowsOk _ hf) t

def strengthened (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ :=
  (e.1, if hasMinor e.1 then max 4 (e.2+1-t) else e.2+1-t)

lemma strengthenGrade {t : ℕ} {e : ℕ × ℕ} (base : HasGrade t (gradedRow t e)) :
    HasGrade t (strengthened t e) := by
  rcases e with ⟨z,h⟩
  cases choice : hasMinor z with
  | false => simpa [strengthened,gradedRow,choice] using base
  | true =>
    by_cases low : h+1-t ≤ 4
    · simpa [strengthened,choice,max_eq_left low] using minorGrade choice t
    · simpa [strengthened,gradedRow,choice,max_eq_right (by omega : 4 ≤ h+1-t)] using base

end InversionFree

namespace BinarySearch
noncomputable section
def frontTop (F : ℕ → List W → Bool) (P : Bool → Bool) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (binaryNode P F (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def frontStart (F : ℕ → List W → Bool) (P : Bool → Bool) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => frontTop F P l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def frontCheck (F : ℕ → List W → Bool) (P : Bool → Bool) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun cuts => (fun g => (fun B => (fun p =>
    frc (avl cuts m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => frontStart F P l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
end
lemma frontOriginal (P : Bool → Bool) (Q : List (ℕ × ℕ)) (t H : ℕ) :
    binaryCheck P [] Q 0 13 t H 0 =
    frontCheck (look1 (lz 0) (mz 0) (pL (Q.map fun _ => 16)) 13 13 12 t) P [] Q 0 13 t H 0 := by
  simp only [binaryCheck, frontCheck, frc_eq, st_eq, binaryStart, frontStart, binaryTop, frontTop]
def chooseOr (a b : Bool) := Bool.rec (motive := fun _ => Bool) a true b
def repeatChoice (n : ℕ) (b : Bool) : Bool := Nat.rec (motive := fun _ => Bool) b (fun _ c => chooseOr false c) n
def rf0 : ℕ := (packHex [0x1ffffbffff, 0x7fffbfffdfffdfff, 0xdfffdfffab800000, 0x0, 0x3fc07f8, 0xff7f80f07bfdef5, 0xff807fe01e081fe0, 0x43fc00ff000ff00, 0xff0007fc0000000, 0x3ff80, 0x7fc00ff807fc03fe, 0x3fe03fe03fc0567, 0xe007e003f003f000, 0x307c07c07f, 0xfefffdfefffdfef7, 0xfbdebfffeffff800, 0x0, 0x0, 0xffffffff00000000])
def rf1 : ℕ := (packHex [0x40000021084200, 0x8, 0x40000020000, 0x100000080000042, 0x2000000])
def rf2 : ℕ := (packHex [0x210842108421, 0x0, 0x8421084210800000, 0x0, 0x0, 0x80000000000000])
def rf3 : ℕ := (packHex [0x210842108421, 0x40000021084200, 0x8421084210800008, 0x40000020000, 0x100000080000042, 0x80000002000000])
def rf4 : ℕ := (packHex [0x1ffffbffff, 0x7fffbfffc0000000, 0x3fffbf, 0xff5fffdfffd70000, 0x3c3c787, 0x8f07878ff7bc1081, 0xe078781e1fef5e1f, 0x87bc3f0f0f00f0f0, 0xf0f80783c000000, 0x3f070, 0x7e3e0fc707e383c1, 0x83c183c183c30007, 0x9f079e0bcf83cf82, 0xc00300007307307f, 0xfefffdfefffdfef0, 0x3fd, 0xebfffef7fffc0000, 0x0, 0xffff0000ffff0000])
def rf5 : ℕ := (packHex [0x2000000, 0x21084010, 0x80000000000, 0x2000001000, 0x8000004000040, 0x1000000000100000])
def rf6 : ℕ := (packHex [0x210840000000, 0x842108400000000, 0x8000000000042108, 0x4210800000000000, 0x0, 0x4000000000000])
def rf7 : ℕ := (packHex [0x210842000000, 0x842108421084010, 0x8000080000042108, 0x4210802000001000, 0x8000004000040, 0x1004000000100000])
def rf8 : ℕ := (packHex [0x1ffff80000, 0x1fffdfff, 0xdfffc000003fffbf, 0xff40000000007bdf, 0x80000000023b0476, 0x8e47608c4239ef1, 0x1c604718118451dc, 0x4223b088ece08ece, 0x8ec704733800000, 0x38e6e, 0x7139ce26e71373b9, 0x73b973b973a2e006, 0x1ce61dcb0e730e70, 0xae72e70e62e62e7f, 0xfefffdfe00000007, 0xfbde0000000003fd, 0xebfffe000001ffff, 0xdffffdffffe00000, 0xff00ff00ff00ff00])
def rf9 : ℕ := (packHex [0x200000000000, 0x2000000000010, 0x4000000000, 0x4000000000000080, 0x400000200000, 0x1000000000008000])
def rf10 : ℕ := (packHex [0x2108400, 0x800000020000000, 0x400000000040000, 0x42108400000, 0x0, 0x200000000000])
def rf11 : ℕ := (packHex [0x200002108400, 0x802000020000010, 0x400004000040000, 0x4000042108400080, 0x400000200000, 0x1000200000008000])
def rf12 : ℕ := (packHex [0x3ffff, 0x1fffc000, 0x1fffa03fff80, 0x1fffdfffc07800, 0x3df800000126c24d, 0x84924d84b2124844, 0x935c2497096f0933, 0x7926c049b9849b9, 0x849b4c24ae600000, 0x26d4d, 0x4db5a9b4d4da6a74, 0x6a746a746a78d455, 0xdad5d1a2ed6aed68, 0xd68d6ad58d58d7f, 0xfe000000fffdfe07, 0xfbc0bfffe00003fd, 0xe00000f00001ffff, 0xdffffc00000fffff, 0xf0f0f0f0f0f0f0f0])
def rf13 : ℕ := (packHex [0x10000100000, 0x200, 0x200000000, 0x200000100000000, 0x20000010002, 0x400])
def rf14 : ℕ := (packHex [0x20, 0x42108001000000, 0x20000000002000, 0x21084, 0x2000000000000000, 0x10000000000])
def rf15 : ℕ := (packHex [0x10000100020, 0x42108001000200, 0x20000200002000, 0x200000100021084, 0x2000020000010002, 0x10000000400])
def rf16 : ℕ := (packHex [0x7fff800000001fff, 0xc0001fff8800003f, 0xff1fffc0001003c0, 0x3c03ff800095a12b, 0x42512b4261094424, 0x4a3212cc84c244aa, 0x21095a4256542565, 0x42562a1299500000, 0x15adb, 0x2b67656db2b6d96a, 0xd96ad96ad975b133, 0x33b33b6199d999da, 0x6b59b59b35b35b00, 0xfffc00fffc00f7, 0xf81e80000ffffbfc, 0x80000f7fffdffff, 0xc00001ffffefffff, 0xcccccccccccccccc])
def rf17 : ℕ := (packHex [0x800008000, 0x100000000000, 0x10000000, 0x10000008000004, 0x800, 0x20])
def rf18 : ℕ := (packHex [0x1, 0x400080000, 0x1000000000100, 0x0, 0x108421000000000, 0x800000000])
def rf19 : ℕ := (packHex [0x800008001, 0x100400080000, 0x1000010000100, 0x10000008000004, 0x108421000000800, 0x800000020])
def rf20 : ℕ := (packHex [0x3fffc0000000, 0x1fffc00003800000, 0x1fffc7001f, 0x81fbff8000486090, 0xc12090c110848210, 0x248e092382210241, 0xe08485c1212c1212, 0xc121960944b00000, 0xb7b7, 0x16dee2db716db89f, 0xb89fb89fb89f7570, 0xef70eee877b877ba, 0xe73b73b70f70f700, 0x1fe0001fef0, 0x3debfffeffff801, 0xebfffef7fffc0000, 0x1ffffdffffefffff, 0xaaaaaaaaaaaaaaaa])
def rf21 : ℕ := (packHex [0x40000421, 0x800008400000000, 0x800000, 0x800000400000, 0x2000001000000000, 0x1])
def rf22 : ℕ := (packHex [0x4210, 0x0, 0x0, 0x84210800, 0x40000000])
def rf23 : ℕ := (packHex [0x40000421, 0x800008400004210, 0x800000, 0x800000400000, 0x2000001084210800, 0x40000001])
def rf24 : ℕ := (packHex [0x1fffc00000000000, 0x1f, 0x8000000000080010, 0x20100000008210, 0x400010000000040, 0x4000808020200202, 0x20100100800000, 0x8626, 0x1018c20261013099, 0x3099309930826000, 0xc600cc806300630, 0xa632630602602600, 0x1fe00000000, 0x3de000000000001, 0xebfffe0000000000, 0x1ffffdffffe00000, 0xaa00aa00aa00aa00])
def rf25 : ℕ := (packHex [0x200040000421, 0x802008400000010, 0x4000800000, 0x4000800000400080, 0x2000401000200000, 0x1000000000008001])
def rf26 : ℕ := (packHex [0x1ffff80000, 0x3fffdfffdfff, 0xdfffc00003bfffbf, 0xff40001fffc77bdf, 0x81fbff80027b64f6, 0xc9e4f6c9d4a79ef1, 0x3cee4f3b93a553dd, 0xe2a7b5c9edec9ede, 0xc9edf64f77b00000, 0x3bfff, 0x77ffeefff77ffbbf, 0xfbbffbbffbbff576, 0xfff6ffeb7ffb7ffa, 0xef7bf7bf6ff6ff7f, 0xfefffdfe0001fef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0xffaaffaaffaaffaa])
def rf27 : ℕ := (packHex [0x2108400, 0x800000020004210, 0x400000000040000, 0x42108400000, 0x84210800, 0x200040000000])
def rf28 : ℕ := (packHex [0x3ffff, 0x1fffc000, 0x1fffa0000000, 0x0, 0x1240248, 0x492480402124844, 0x9300248008080920, 0x412400490004900, 0x490002480000000, 0x26d00, 0x4d8009b004d80274, 0x274027402780445, 0xc005c002e002e000, 0x205805807f, 0xfe000000fffdfe07, 0xfbc0bfffe0000000, 0x0, 0x0, 0xf0f0f0f000000000])
def rf29 : ℕ := (packHex [0x10000100000, 0x40000021084200, 0x200000008, 0x200040100020000, 0x100020080010042, 0x2000400])
def rf30 : ℕ := (packHex [0x20, 0x0, 0x20000000000000, 0x0, 0x0, 0x0])
def rf31 : ℕ := (packHex [0x10000100020, 0x40000021084200, 0x20000200000008, 0x200040100020000, 0x100020080010042, 0x2000400])
def rf32 : ℕ := (packHex [0x1fffc00000, 0x1f8000000004000, 0x8000008010000000, 0xc000300210001, 0x80040001080010, 0x8001040004200000, 0x2505, 0x494a09050482814, 0x2814281428185450, 0xca50c0a065286528, 0x52852a508508500, 0x1fe00, 0x3c0bfffe0000001, 0xe00000f000000000, 0x1ffffc00000fffff, 0xa0a0a0a0a0a0a0a0])
def rf33 : ℕ := (packHex [0x10040100421, 0x800008400000200, 0x200800000, 0x200800100400000, 0x2000021000010002, 0x401])
def rf34 : ℕ := (packHex [0x3ffff, 0x3fffdfffc000, 0x1fffdfffa3bfff80, 0x1fffdfffc7781f, 0xbdfbff80016ee2dd, 0xc5b2ddc5b296ca54, 0xb7de2db78b6f0b73, 0xe796edc5bbbc5bbb, 0xc5bbde2deef00000, 0x2ffff, 0x5fffebfff5fffaff, 0xfafffafffafff575, 0xfff5ffeafffafffa, 0xef7bf7bf5ff5ff7f, 0xfe0001fefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0xfafafafafafafafa])
def rf35 : ℕ := (packHex [0x20, 0x42108001004210, 0x20000000002000, 0x21084, 0x2000000084210800, 0x10040000000])
def rf36 : ℕ := (packHex [0x7fff800000000000, 0x3f, 0xff1fffc000100000, 0x818103, 0x201030261080000, 0x4030100c04c2440a, 0x1081a0206002060, 0x206001018000000, 0x15050, 0x2a26054502a28140, 0x8140814081410003, 0x13031a0189818982, 0x4001000031031000, 0xfffc00fffc00f0, 0x3fc, 0x80000f7fffc0000, 0x0, 0xcccc0000cccc0000])
def rf37 : ℕ := (packHex [0x802008000, 0x100021084010, 0x80010000000, 0x10002008001004, 0x8000004000840, 0x1000000000100020])
def rf38 : ℕ := (packHex [0x400000000, 0x100, 0x0, 0x0, 0x0])
def rf39 : ℕ := (packHex [0x802008000, 0x100421084010, 0x80010000100, 0x10002008001004, 0x8000004000840, 0x1000000000100020])
def rf40 : ℕ := (packHex [0x1fff, 0xc00000000000003f, 0xff000000000003c0, 0x110022, 0x40220040010420, 0x820020800804088, 0x1100044400444, 0x44200211000000, 0x10a4a, 0x21214424a2125128, 0x512851285120a002, 0x10a2194108510850, 0x2a50a50a20a20a00, 0xfffc0000000007, 0xf81e0000000003fc, 0x80000000001ffff, 0xc00001ffffe00000, 0xcc00cc00cc00cc00])
def rf41 : ℕ := (packHex [0x200800008000, 0x2100000000010, 0x4010000000, 0x4010000008000084, 0x400000200800, 0x1000000000008020])
def rf42 : ℕ := (packHex [0x1ffff80000, 0x7fff80001fffdfff, 0xdfffdfff883fffbf, 0xff5fffc000107bdf, 0xbc03ff8002bfa57f, 0x4af57f4ae52bdef5, 0x5e7257dc95c655fe, 0x632bfacafef4afef, 0x4afe7a57bbd00000, 0x3deff, 0x7b7fef6ff7b7fbfb, 0xfbfbfbfbfbf7f137, 0x3ff73feb9ffb9ffa, 0xef7bf79f77f77f7f, 0xfefffdfefffc00f7, 0xfbde80000ffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0xffccffccffccffcc])
def rf43 : ℕ := (packHex [0x2108401, 0x800000420080000, 0x401000000040100, 0x42108400000, 0x108421000000000, 0x200800000000])
def rf44 : ℕ := (packHex [0x1fff80000000, 0x1fffc000000000, 0x3c00000000048009, 0x10090020004004, 0x210008400420022, 0x100480012100121, 0x12080088400000, 0x4849, 0x925212490924860, 0x4860486048709011, 0x1291112089488948, 0x948948910910900, 0xfffc0007, 0xf8008000000003fc, 0xf00001ffff, 0xc0000000000fffff, 0xc0c0c0c0c0c0c0c0])
def rf45 : ℕ := (packHex [0x10800108000, 0x100000000200, 0x210000000, 0x210000108000004, 0x20000010802, 0x420])
def rf46 : ℕ := (packHex [0x3ffff, 0x7fff80001fffdfff, 0xc0001fffa83fffbf, 0xff1fffdfffd07bc0, 0x3dfbff8001b7e36f, 0xc6d36fc6f31b4c64, 0xdb7e36df8def4dbb, 0x279b7e46dfdc6dfd, 0xc6df6e36bf700000, 0x37fdf, 0x6ff7edfdf6fefb7e, 0xfb7efb7efb7df577, 0xfbf7fbe3fdfbfdfa, 0x6f79f7bf7df7df7f, 0xfefffc00fffdfef7, 0xfbdebfffeffffbfd, 0xe80000f7fffdffff, 0xdffffdffffefffff, 0xfcfcfcfcfcfcfcfc])
def rf47 : ℕ := (packHex [0x21, 0x42108401080000, 0x21000000002100, 0x21084, 0x2108421000000000, 0x10800000000])
def rf48 : ℕ := (packHex [0x3fffc0000000, 0x1fffc00003800000, 0x0, 0x480090, 0x120900100848210, 0x2480092002000240, 0x4800120001200, 0x120000940000000, 0xb780, 0x16c002d8016c009e, 0x9e009e009c0560, 0xe000e00070007000, 0x300c00c000, 0x1fe0001fef0, 0x3debfffeffff800, 0x0, 0x0, 0xaaaaaaaa00000000])
def rf49 : ℕ := (packHex [0x40000421, 0x840008421084200, 0x800008, 0x840000420000, 0x2100001080000042, 0x2000001])
def rf50 : ℕ := (packHex [0x1ffff80000, 0x0, 0x3fffbf, 0xff40000000000000, 0x2030406, 0x8040608c4201081, 0x6040181184501c, 0x22030080c0080c0, 0x80c004030000000, 0x38060, 0x70380e0607030381, 0x381038103820006, 0x1c061c0b0e030e00, 0x800200006206207f, 0xfefffdfe00000000, 0x3fd, 0xebfffe0000000000, 0x0, 0xff000000ff000000])
def rf51 : ℕ := (packHex [0x200002000000, 0x2000021084010, 0x84000000000, 0x4000002000001080, 0x8400004200040, 0x1000000000108000])
def rf52 : ℕ := (packHex [0x800000000000000, 0x40000, 0x0, 0x0, 0x0])
def rf53 : ℕ := (packHex [0x200002000000, 0x802000021084010, 0x84000040000, 0x4000002000001080, 0x8400004200040, 0x1000000000108000])
def rf54 : ℕ := (packHex [0x3ffff, 0x0, 0x3fff80, 0x1fffdfffc00000, 0x102c205, 0x84020584b2100000, 0x80582016096f0813, 0x7902c040b0040b0, 0x40b00202c000000, 0x26040, 0x4c34098404c20240, 0x240024002400005, 0x9a059002cd02cd00, 0x5005007f, 0xfe000000fffdfe00, 0x3fd, 0xe00000f000000000, 0x0, 0xf0f00000f0f00000])
def rf55 : ℕ := (packHex [0x10002100000, 0x21084210, 0x80200000000, 0x200002100001000, 0x8020004010042, 0x1000000000100400])
def rf56 : ℕ := (packHex [0x42108000000000, 0x2000, 0x0, 0x0, 0x0])
def rf57 : ℕ := (packHex [0x10002100000, 0x42108021084210, 0x80200002000, 0x200002100001000, 0x8020004010042, 0x1000000000100400])
def rf58 : ℕ := (packHex [0x1fffc000, 0x3fff80, 0x7800, 0x220044, 0x80440080020840, 0x1040041001040110, 0x202200088800888, 0x88400422000000, 0x20c4c, 0x41318824c4126230, 0x623062306220c004, 0x18c411820c620c60, 0xc60c60c40c40c7f, 0xfe00000000000007, 0xfbc00000000003fd, 0xe00000000001ffff, 0xdffffc0000000000, 0xf000f000f000f000])
def rf59 : ℕ := (packHex [0x210000100000, 0x2000000000210, 0x4200000000, 0x4200000100000080, 0x420000210002, 0x1000000000008400])
def rf60 : ℕ := (packHex [0x1ffffbffff, 0x1fffdfff, 0xdfffdfffa03fffbf, 0xff5fffdfffc07bdf, 0xbdf80000033fc67f, 0x8cf67f8cf633def5, 0x9f7c679f19ef59ff, 0x47b3fc8cfff8cfff, 0x8cff7c67bfe00000, 0x3ef6f, 0x7dbdefb6f7db7bfd, 0x7bfd7bfd7bfaf457, 0xdef7ddebef7bef78, 0xaf7af7af7af7af7f, 0xfefffdfefffdfe07, 0xfbdebfffe00003fd, 0xebfffef00001ffff, 0xdffffdffffefffff, 0xfff0fff0fff0fff0])
def rf61 : ℕ := (packHex [0x2108420, 0x842108021000000, 0x420000000042000, 0x42108421084, 0x2000000000000000, 0x210000000000])
def rf62 : ℕ := (packHex [0x7fff800000001fff, 0xc0001fff88000000, 0x0, 0x940128, 0x251280201094424, 0x4a0012c0040004a0, 0x9400250002500, 0x250001280000000, 0x15a80, 0x2b40056802b4016a, 0x16a016a01740123, 0x2003200190019000, 0x1034034000, 0xfffc00fffc00f7, 0xf81e80000ffff800, 0x0, 0x0, 0xcccccccc00000000])
def rf63 : ℕ := (packHex [0x800008000, 0x40100021084200, 0x10000008, 0x10040008020004, 0x100000080000842, 0x2000020])
def rf64 : ℕ := (packHex [0x1, 0x0, 0x1000000000000, 0x0, 0x0, 0x0])
def rf65 : ℕ := (packHex [0x800008001, 0x40100021084200, 0x1000010000008, 0x10040008020004, 0x100000080000842, 0x2000020])
def rf66 : ℕ := (packHex [0x3ff8000002000, 0x4000004000000000, 0x2000080000000, 0x2000004000040000, 0x4000020000100000, 0x1293, 0x24660493024980a, 0x980a980a98153130, 0x23302a601198119a, 0x6319319305305300, 0xf0, 0x1e80000ffff800, 0x80000f7fffc0000, 0x1ffffefffff, 0x8888888888888888])
def rf67 : ℕ := (packHex [0x840008421, 0x800108400000000, 0x10800000, 0x10800008400004, 0x2000001000000800, 0x21])
def rf68 : ℕ := (packHex [0x7fffbfffc0001fff, 0xdfffdfff8b80003f, 0xff1fffdfffd703df, 0xbdfbff8000dde1bb, 0xc371bbc3718dc634, 0x6ebe1bef86e346eb, 0xe18ddfc3777c3777, 0xc377be1bddf00000, 0x1ffff, 0x3fffe7fff3fff9ff, 0xf9fff9fff9fff573, 0xfff3ffe9fff9fffa, 0xef7bf7bf3ff3ff00, 0xfffdfefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0xeeeeeeeeeeeeeeee])
def rf69 : ℕ := (packHex [0x1, 0x400084210, 0x1000000000100, 0x0, 0x108421084210800, 0x840000000])
def rf70 : ℕ := (packHex [0x1ffffbffff, 0x7fffbfffc0000000, 0x0, 0x0, 0x3c00780, 0xf07800f07bc1081, 0xe00078001e081e00, 0x43c000f0000f000, 0xf00007800000000, 0x3f000, 0x7e000fc007e003c0, 0x3c003c003c00007, 0x80078003c003c000, 0x7007007f, 0xfefffdfefffdfef0, 0x0, 0x0, 0x0, 0xffff000000000000])
def rf71 : ℕ := (packHex [0x2000000, 0x40000021084210, 0x80000000008, 0x42000021000, 0x108000084000042, 0x1000000002100000])
def rf72 : ℕ := (packHex [0x210840000000, 0x0, 0x8000000000000000, 0x0, 0x0, 0x0])
def rf73 : ℕ := (packHex [0x210842000000, 0x40000021084210, 0x8000080000000008, 0x42000021000, 0x108000084000042, 0x1000000002100000])
def rf74 : ℕ := (packHex [0x3fffc0000000, 0x0, 0x1fffc70000, 0x404080, 0x8100808110840000, 0x2008080202210201, 0x8084050101001010, 0x101800804000000, 0xb030, 0x161e02c301618081, 0x8081808180830000, 0x8f008e0847804782, 0xc003000003003000, 0x1fe0001fef0, 0x1, 0xebfffef7fffc0000, 0x0, 0xaaaa0000aaaa0000])
def rf75 : ℕ := (packHex [0x42000421, 0x800008421084010, 0x80000800000, 0x802000401000, 0x2008001004000040, 0x1000000000100001])
def rf76 : ℕ := (packHex [0x1ffff80000, 0x1fffdfff, 0xdfffc00000000000, 0x0, 0x2380470, 0x8e4700804239ef1, 0x1c004700100011c0, 0x238008e0008e00, 0x8e0004700000000, 0x38e00, 0x71000e20071003b8, 0x3b803b803a00006, 0x6000300030000, 0x6006007f, 0xfefffdfe00000007, 0xfbde000000000000, 0x0, 0x0, 0xff00ff0000000000])
def rf77 : ℕ := (packHex [0x200000000000, 0x42000021084210, 0x4000000008, 0x4000040000020080, 0x100400080200042, 0x1000000002008000])
def rf78 : ℕ := (packHex [0x2108400, 0x0, 0x400000000000000, 0x0, 0x0, 0x0])
def rf79 : ℕ := (packHex [0x200002108400, 0x42000021084210, 0x400004000000008, 0x4000040000020080, 0x100400080200042, 0x1000000002008000])
def rw0 : W := ⟨rf0, rf1, rf2, rf3, 3⟩
def rw1 : W := ⟨rf4, rf5, rf6, rf7, 3⟩
def rw2 : W := ⟨rf8, rf9, rf10, rf11, 3⟩
def rw3 : W := ⟨rf12, rf13, rf14, rf15, 3⟩
def rw4 : W := ⟨rf16, rf17, rf18, rf19, 3⟩
def rw5 : W := ⟨rf20, rf21, rf22, rf23, 3⟩
def rw6 : W := ⟨rf24, rf25, 0, rf25, 0⟩
def rw7 : W := ⟨rf26, 0, rf27, rf27, 0⟩
def rw8 : W := ⟨rf28, rf29, rf30, rf31, 0⟩
def rw9 : W := ⟨rf32, rf33, 0, rf33, 0⟩
def rw10 : W := ⟨rf34, 0, rf35, rf35, 0⟩
def rw11 : W := ⟨rf36, rf37, rf38, rf39, 0⟩
def rw12 : W := ⟨rf40, rf41, 0, rf41, 0⟩
def rw13 : W := ⟨rf42, 0, rf43, rf43, 0⟩
def rw14 : W := ⟨rf44, rf45, 0, rf45, 0⟩
def rw15 : W := ⟨rf46, 0, rf47, rf47, 0⟩
def rw16 : W := ⟨rf48, rf49, 0, rf49, 0⟩
def rw17 : W := ⟨rf50, rf51, rf52, rf53, 0⟩
def rw18 : W := ⟨rf54, rf55, rf56, rf57, 0⟩
def rw19 : W := ⟨rf58, rf59, 0, rf59, 0⟩
def rw20 : W := ⟨rf60, 0, rf61, rf61, 0⟩
def rw21 : W := ⟨rf62, rf63, rf64, rf65, 0⟩
def rw22 : W := ⟨rf66, rf67, 0, rf67, 0⟩
def rw23 : W := ⟨rf68, 0, rf69, rf69, 0⟩
def rw24 : W := ⟨rf70, rf71, rf72, rf73, 0⟩
def rw25 : W := ⟨rf74, rf75, 0, rf75, 0⟩
def rw26 : W := ⟨rf76, rf77, rf78, rf79, 0⟩
def rv0 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw6]
def rv1 : List W := [rw0, rw1, rw7, rw2, rw3, rw4, rw5]
def rv2 : List W := [rw0, rw1, rw2, rw3, rw8, rw4, rw5]
def rv3 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw9]
def rv4 : List W := [rw0, rw1, rw2, rw10, rw3, rw4, rw5]
def rv5 : List W := [rw0, rw1, rw2, rw3, rw4, rw11, rw5]
def rv6 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw12]
def rv7 : List W := [rw0, rw1, rw13, rw2, rw3, rw4, rw5]
def rv8 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw14]
def rv9 : List W := [rw0, rw1, rw2, rw15, rw3, rw4, rw5]
def rv10 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw16]
def rv11 : List W := [rw0, rw1, rw2, rw17, rw3, rw4, rw5]
def rv12 : List W := [rw0, rw1, rw2, rw3, rw18, rw4, rw5]
def rv13 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw19]
def rv14 : List W := [rw0, rw1, rw20, rw2, rw3, rw4, rw5]
def rv15 : List W := [rw0, rw1, rw2, rw3, rw4, rw21, rw5]
def rv16 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw22]
def rv17 : List W := [rw0, rw1, rw2, rw3, rw23, rw4, rw5]
def rv18 : List W := [rw0, rw1, rw24, rw2, rw3, rw4, rw5]
def rv19 : List W := [rw0, rw1, rw2, rw3, rw4, rw5, rw25]
def rv20 : List W := [rw0, rw1, rw2, rw26, rw3, rw4, rw5]
def rz0 : ℕ := (packHex [0x275ace94a4e73, 0x9d6759ce95ad2939, 0xcab5aceb58d275ac, 0xeb58d2b4a4ed59d6, 0x75aca93a5274aceb, 0x38c65394e738ce91])
def rz1 : ℕ := (packHex [0x295ad2739ce94, 0x9d695a5275ace739, 0xc6b5ad2b594e75ad, 0x2b594e939ced5a56, 0x95ace949ce73a4eb, 0x48c63394a7394e92])
def rz2 : ℕ := (packHex [0x293a5293a5274, 0xace94a56739ce759, 0x4a74a5274956559d, 0x6759ced3ad694a52, 0x93ad2559d6b3b467, 0x584672952339c693])
def rz3 : ℕ := (packHex [0x2b3aceb3ace73, 0x9d2949ceb4ad2749, 0xce95ad6758d655ad, 0x6758d6d3aceb4a52, 0x75ad253a5293ace7, 0x58c67294e739c691])
def rz4 : ℕ := (packHex [0x2b4ad2b4ad274, 0xa4e739d2b3ace739, 0xce75ad69595635ad, 0x695956d4ad2939ce, 0x75ad2749ce73a4e9, 0x58c67194a739ca92])
def rz5 : ℕ := (packHex [0x2949d2759d6b4, 0xa5293a4e739ceb39, 0x4eb49d6b39d253a5, 0x293956959d6d3ace, 0xb49ce74aceb5a46b, 0x38c2738d2719ce53])
def rz6 : ℕ := (packHex [0x2759d6949d2b4, 0xa5673ad295a56b39, 0xcab4aceb39d274ac, 0xeb39d2b49d2d59ce, 0xb4a4a74ad675a4eb, 0x38c6538d2738ce53])
def rz7 : ℕ := (packHex [0x295a56739ceb3, 0x9d694ace759d6b49, 0xc6b3ad2b49ce73ad, 0x2b49ce939ced5a52, 0xb39ca53ad695aceb, 0x48c6338527394e73])
def rz8 : ℕ := (packHex [0x2b39d6b39d694, 0xad293a52b4a56759, 0xce94ad6739d654ad, 0x6739d6d39d6b4a4e, 0x94a4e54ad6b3a4e7, 0x58c6728d2739c653])
def rz9 : ℕ := (packHex [0x2b4a56b4a5673, 0xace739ceb39d6959, 0xce73ad6949d633ad, 0x6949d6d4a56939ce, 0x739ca53ad6b4ace9, 0x58c671852739ca73])
def rz10 : ℕ := (packHex [0x294a4e94a4e73, 0x9ceb59ce739ce749, 0x4a94a52948d6759d, 0x6b58ced5ace95ad6, 0x73ad2939d294ac67, 0x58467394e339ce91])
def rz11 : ℕ := (packHex [0x274a5274a52b5, 0x9d274a52739ceb39, 0x4ab59ceb59ce54a4, 0xe9495294a52d39d6, 0xb59ca95ace75b46b, 0x38c253952718ce93])
def rz12 : ℕ := (packHex [0x293a5273ad695, 0xa4e739d2739ce739, 0x4e959d6759d234a5, 0x27495693ad6b3a52, 0x959d255aceb3b467, 0x38c272952719c693])
def rz13 : ℕ := (packHex [0x273ad693a5295, 0xa5274a5694ad6739, 0xca95ace759d255ac, 0xe759d2b3a52b49d2, 0x95aca55ad673b4e7, 0x38c652952738c693])
def rz14 : ℕ := (packHex [0x294ad6739ce75, 0x9ce739d673ad6949, 0xc675ad2959ce35ad, 0x2959ce939ce939ce, 0x75ace75ad694b4e9, 0x48c6319527394a93])
def rz15 : ℕ := (packHex [0x2949d2949d293, 0xaceb3ad2739ce759, 0x4a93a5293956749d, 0x6b39ced59d695ace, 0xb3a4e749d6b5a467, 0x5846738d2339ce53])
def rz16 : ℕ := (packHex [0x2b59ceb59ce73, 0x9d6b39ceb5a52949, 0xceb4ad6b38d674ad, 0x6b38d6d59ced5ace, 0x74a4e73a5294a4eb, 0x58c6738ce739ce51])
def rz17 : ℕ := (packHex [0x2b5a52b5a5293, 0xa56b4a4eb59ce739, 0xceb3ad6b495673ad, 0x6b4956d5a52d5ad2, 0x939ca539ce73a4eb, 0x58c67384a739ce72])
def rz18 : ℕ := (packHex [0x2739ce74a5294, 0xa4e94a52739ce738, 0xca949d294952549d, 0x29494e95ad693ad6, 0xb39d2959ceb5b467, 0x384273952319ce93])
def rz19 : ℕ := (packHex [0x294a4e75ace73, 0x9d2949ce739ce939, 0x4eb59d6b58d254a5, 0x2948d695aced3ad6, 0x759d293a4e94ac6b, 0x38c27394e719ce91])
def rz20 : ℕ := (packHex [0x274a52739ce94, 0xa4e75ad6739ce739, 0x4694a4e94952759c, 0xeb59ceb4a52959d6, 0xb3aca959d675b467, 0x384653952338ce93])
def rz21 : ℕ := (packHex [0x254a4a739ca52, 0x9525494a74a4e729, 0xcab5aceb58d275ac, 0xeb58d294a4eb59d6, 0x75aca93a5274a4eb, 0x38c65394e738ce91])
def rz22 : ℕ := (packHex [0x274a4e5294a73, 0x952749ce54a4a529, 0xc6b5ad2b594e75ad, 0x2b594e739ceb5a56, 0x95ace949ce739ceb, 0x48c63394a7394e92])
def rz23 : ℕ := (packHex [0x2729ce729ce53, 0xa4a739d25294a549, 0x4a74a5274956559d, 0x6759ceb3ad674a52, 0x93ad2559d6b3ac67, 0x584672952339c693])
def rz24 : ℕ := (packHex [0x292a4a92a4a52, 0x94e7394a93a4e539, 0xce95ad6758d655ad, 0x6758d6b3ace94a52, 0x75ad253a5293a4e7, 0x58c67294e739c691])
def rz25 : ℕ := (packHex [0x293a4e93a4e53, 0x9ca5294e92a4a529, 0xce75ad69595635ad, 0x695956b4ad2739ce, 0x75ad2749ce739ce9, 0x58c67194a739ca92])
def rz26 : ℕ := (packHex [0x27394e5495293, 0x9ce729ca5294a929, 0x4eb49d6b39d253a5, 0x293956759d6b3ace, 0xb49ce74aceb59c6b, 0x38c2738d2719ce53])
def rz27 : ℕ := (packHex [0x2549527394e93, 0x9d252a4e749d2929, 0xcab4aceb39d274ac, 0xeb39d2949d2b59ce, 0xb4a4a74ad6759ceb, 0x38c6538d2738ce53])
def rz28 : ℕ := (packHex [0x2749d25294a92, 0x95273a4a54952939, 0xc6b3ad2b49ce73ad, 0x2b49ce739ceb5a52, 0xb39ca53ad695a4eb, 0x48c6338527394e73])
def rz29 : ℕ := (packHex [0x2929529295273, 0xa4e729ce939d2549, 0xce94ad6739d654ad, 0x6739d6b39d694a4e, 0x94a4e54ad6b39ce7, 0x58c6728d2739c653])
def rz30 : ℕ := (packHex [0x2939d2939d252, 0xa4a5294a92952749, 0xce73ad6949d633ad, 0x6949d6b4a56739ce, 0x739ca53ad6b4a4e9, 0x58c671852739ca73])
def rz31 : ℕ := (packHex [0x2739ca739ca52, 0x94a9494a5294a539, 0x4a94a52948d6759d, 0x6b58ceb5ace75ad6, 0x73ad2939d294a467, 0x58467394e339ce91])
def rz32 : ℕ := (packHex [0x2539ce539ce94, 0x94e539ce5294a929, 0x4ab59ceb59ce54a4, 0xe9495274a52b39d6, 0xb59ca95ace75ac6b, 0x38c253952718ce93])
def rz33 : ℕ := (packHex [0x2729ce52a5274, 0x9ca5294e5294a529, 0x4e959d6759d234a5, 0x27495673ad693a52, 0x959d255aceb3ac67, 0x38c272952719c693])
def rz34 : ℕ := (packHex [0x252a52729ce74, 0x9ce539d273a52529, 0xca95ace759d255ac, 0xe759d293a52949d2, 0x95aca55ad673ace7, 0x38c652952738c693])
def rz35 : ℕ := (packHex [0x273a525294a54, 0x94a5295252a52739, 0xc675ad2959ce35ad, 0x2959ce739ce739ce, 0x75ace75ad694ace9, 0x48c6319527394a93])
def rz36 : ℕ := (packHex [0x27394e7394e72, 0xa4a92a4e5294a549, 0x4a93a5293956749d, 0x6b39ceb59d675ace, 0xb3a4e749d6b59c67, 0x5846738d2339ce53])
def rz37 : ℕ := (packHex [0x29494a9494a52, 0x9529294a949ce739, 0xceb4ad6b38d674ad, 0x6b38d6b59ceb5ace, 0x74a4e73a52949ceb, 0x58c6738ce739ce51])
def rz38 : ℕ := (packHex [0x2949ce949ce72, 0x9d2939ca9494a529, 0xceb3ad6b495673ad, 0x6b4956b5a52b5ad2, 0x939ca539ce739ceb, 0x58c67384a739ce72])
def rz39 : ℕ := (packHex [0x25294a539ce73, 0x9ca739ce5294a528, 0xca949d294952549d, 0x29494e75ad673ad6, 0xb39d2959ceb5ac67, 0x384273952319ce93])
def rz40 : ℕ := (packHex [0x2739ca54a4a52, 0x94e7394a5294a729, 0x4eb59d6b58d254a5, 0x2948d675aceb3ad6, 0x759d293a4e94a46b, 0x38c27394e719ce91])
def rz41 : ℕ := (packHex [0x2539ce5294a73, 0x9ca54a525294a529, 0x4694a4e94952759c, 0xeb59ce94a52759d6, 0xb3aca959d675ac67, 0x384653952338ce93])
def rz42 : ℕ := (packHex [0x2339c65294631, 0x8ce338c6539ca519, 0xca94a4a948ce74a4, 0xa948ce739ca94952, 0x54a4a929ce539ce9, 0x28c65394e738ce91])
def rz43 : ℕ := (packHex [0x2539ca318c652, 0x8ce5394a339c6319, 0xc694a4e9494a74a4, 0xe9494a5294a949d2, 0x74a4e9394a5294e9, 0x38c63394a7394e92])
def rz44 : ℕ := (packHex [0x25194a5194a32, 0x9c65294e318c6339, 0x4a539ce539525495, 0x2549ca92a52539ce, 0x72a525495292a465, 0x484672952339c693])
def rz45 : ℕ := (packHex [0x2719c6719c631, 0x8ca528c6729ca329, 0xce74a52548d254a5, 0x2548d292a4a739ce, 0x54a52529ce729ce5, 0x48c67294e739c691])
def rz46 : ℕ := (packHex [0x2729ca729ca32, 0x946318ca719c6319, 0xce54a527495234a5, 0x27495293a4e5294a, 0x54a527394a5294e7, 0x48c67194a739ca92])
def rz47 : ℕ := (packHex [0x2528ca338ce72, 0x94a51946318c6719, 0x4e93952929ce529c, 0xe729525495292a4a, 0x9394e73a4a949469, 0x28c2738d2719ce53])
def rz48 : ℕ := (packHex [0x2338ce528ca72, 0x94e319ca5394e719, 0xca93a4a929ce73a4, 0xa929ce7394e9494a, 0x939ca73a525494e9, 0x28c6538d2738ce53])
def rz49 : ℕ := (packHex [0x25394e318c671, 0x8ce529c6338ce729, 0xc692a4e939ca72a4, 0xe939ca5294a949ce, 0x9294a52a52749ce9, 0x38c6338527394e73])
def rz50 : ℕ := (packHex [0x2718ce718ce52, 0x9ca5194a7294e339, 0xce73a52529d253a5, 0x2529d292952739ca, 0x739ce53a529294e5, 0x48c6728d2739c653])
def rz51 : ℕ := (packHex [0x27294e7294e31, 0x9c6318c6718ce539, 0xce52a52739d232a5, 0x2739d2939d25294a, 0x5294a52a52939ce7, 0x48c671852739ca73])
def rz52 : ℕ := (packHex [0x2529465294631, 0x8c6738c6318c6329, 0x4a739ce738d27495, 0x2948ca94a4a54a52, 0x52a529294e739c65, 0x48467394e339ce91])
def rz53 : ℕ := (packHex [0x23294a3294a73, 0x8ca3294a318c6719, 0x4a9494a949ca539c, 0xa7394e539ce92952, 0x9494a94a4a54a469, 0x28c253952718ce93])
def rz54 : ℕ := (packHex [0x25194a319ce53, 0x946318ca318c6319, 0x4e74952549ce339c, 0xe5395252a52729ce, 0x7495254a4a92a465, 0x28c272952719c693])
def rz55 : ℕ := (packHex [0x2319ce5194a53, 0x94a3294e529ce319, 0xca74a4a549ce54a4, 0xa549ce729ce7394e, 0x74a4a54a5252a4e5, 0x28c652952738c693])
def rz56 : ℕ := (packHex [0x2529ce318c633, 0x8c6318ce319ce529, 0xc654a4e749ca34a4, 0xe749ca5294a5294a, 0x54a4e74a5273a4e7, 0x38c6319527394a93])
def rz57 : ℕ := (packHex [0x2528ca528ca51, 0x9c6719ca318c6339, 0x4a729ce729527395, 0x2929ca9495254a4a, 0x929ce73952949465, 0x4846738d2339ce53])
def rz58 : ℕ := (packHex [0x2738c6738c631, 0x8ce718c67394a529, 0xce93a52928d273a5, 0x2928d29494a94a4a, 0x539ce729ce7394e9, 0x48c6738ce739ce51])
def rz59 : ℕ := (packHex [0x27394a7394a51, 0x94e72946738c6319, 0xce92a529395272a5, 0x293952949ce94a4e, 0x7294a5294a5294e9, 0x48c67384a739ce72])
def rz60 : ℕ := (packHex [0x2318c63294a52, 0x9465294a318c6318, 0xca7394e7394e5394, 0xe7394a54a5252a52, 0x929529494a94a465, 0x284273952319ce93])
def rz61 : ℕ := (packHex [0x252946339c631, 0x8ca528c6318c6519, 0x4e94952948ce539c, 0xe738d254a4a92a52, 0x54952929ca739c69, 0x28c27394e719ce91])
def rz62 : ℕ := (packHex [0x23294a318c652, 0x946339ce318c6319, 0x46739ca7394e7494, 0xa949ca739ce54952, 0x92a4a9495254a465, 0x284653952338ce93])
def rz63 : ℕ := (packHex [0x212942318c210, 0x84a1284232946309, 0xca739c6738ca739c, 0x6738ca52946738ce, 0x339c67194a3294e7, 0x18c65394e738ce91])
def rz64 : ℕ := (packHex [0x2329461084231, 0x84a328c612942109, 0xc6739ca73946739c, 0xa73946318c67394e, 0x539ca728c6318ce7, 0x28c63394a7394e92])
def rz65 : ℕ := (packHex [0x2308c6308c611, 0x942318ca10842129, 0x4a3294a3294e538c, 0xe339c6719ce3294a, 0x519ce338ce719c63, 0x384672952339c693])
def rz66 : ℕ := (packHex [0x2509425094210, 0x8463184251946119, 0xce539ce338ce539c, 0xe338ce719c65294a, 0x339ce3194a5194e3, 0x38c67294e739c691])
def rz67 : ℕ := (packHex [0x2519465194611, 0x8c21084650942109, 0xce339ce5394e339c, 0xe5394e729ca318c6, 0x339ce528c6318ce5, 0x38c67194a739ca92])
def rz68 : ℕ := (packHex [0x2318461284a51, 0x8c6308c210842509, 0x4e728ce719ca5194, 0xa5194e338ce719c6, 0x728ca529c6738c67, 0x18c2738d2719ce53])
def rz69 : ℕ := (packHex [0x21284a3184651, 0x8ca10946328ca509, 0xca729c6719ca729c, 0x6719ca528ca738c6, 0x72946529ce338ce7, 0x18c6538d2738ce53])
def rz70 : ℕ := (packHex [0x2328ca1084250, 0x84a319421284a519, 0xc6719ca729c6719c, 0xa729c6318c67394a, 0x718c6319ce5394e7, 0x28c6338527394e73])
def rz71 : ℕ := (packHex [0x25084a5084a31, 0x946308c6518ca129, 0xce529ce319ce529c, 0xe319ce718ce52946, 0x5294a329ce718ce3, 0x38c6728d2739c653])
def rz72 : ℕ := (packHex [0x2518ca518ca10, 0x942108425084a329, 0xce319ce529ce319c, 0xe529ce7294e318c6, 0x318c6319ce7294e5, 0x38c671852739ca73])
def rz73 : ℕ := (packHex [0x2318c2318c210, 0x8425284210842119, 0x4a5294a528ce738c, 0xe738c6739c6339ce, 0x319ce718ca529463, 0x38467394e339ce91])
def rz74 : ℕ := (packHex [0x2118c6118c652, 0x846118c610842509, 0x4a738c6739c65294, 0x65294a3294a718ce, 0x738c6739c6339c67, 0x18c253952718ce93])
def rz75 : ℕ := (packHex [0x2308c61094a32, 0x8c21084610842109, 0x4e538ce339ca3294, 0xa3294e319ce5194a, 0x538ce339c6719c63, 0x18c272952719c693])
def rz76 : ℕ := (packHex [0x21094a308c632, 0x8c6118ca3194a109, 0xca539c6339ca539c, 0x6339ca5194a528ca, 0x539c6339ce319ce3, 0x18c652952738c693])
def rz77 : ℕ := (packHex [0x23194a1084212, 0x8421084a1094a319, 0xc6339ca539c6339c, 0xa539c6318c6318c6, 0x339ca539ce529ce5, 0x28c6319527394a93])
def rz78 : ℕ := (packHex [0x2318463184630, 0x9425094610842129, 0x4a5194a5194e728c, 0xe719c6738ce339c6, 0x7194a528ce738c63, 0x3846738d2339ce53])
def rz79 : ℕ := (packHex [0x2528425284210, 0x84a50842528c6319, 0xce729ce718ce729c, 0xe718ce738c6739c6, 0x3294a5194a528ce7, 0x38c6738ce739ce51])
def rz80 : ℕ := (packHex [0x2528c6528c630, 0x8ca518c252842109, 0xce719ce7294e719c, 0xe7294e7394a739ca, 0x518c6318c6318ce7, 0x38c67384a739ce72])
def rz81 : ℕ := (packHex [0x210842118c631, 0x8c2318c610842108, 0xca528ca5294a528c, 0xa52946339ce319ce, 0x718ce738c6739c63, 0x184273952319ce93])
def rz82 : ℕ := (packHex [0x2318c21294210, 0x8463184210842309, 0x4e738ce738ca5294, 0xa528ce339c6719ce, 0x338ce71946529467, 0x18c27394e719ce91])
def rz83 : ℕ := (packHex [0x2118c61084231, 0x8c21294a10842109, 0x46529465294a738c, 0x6739c65294a338ce, 0x719c6738ce339c63, 0x184653952338ce93])
def rootL : ℕ := (packHex [0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xfff7ffebfffbfffa, 0xef7bf7bf7ff7ff7f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0x0])
def rootM : ℕ := (packHex [0x1ffffbffff, 0x7fffbfffdfffdfff, 0xdfffdfffabbfffbf, 0xff5fffdfffd77bdf, 0xbdfbffbffbfff7ff, 0xeff7ffeff7bfdef5, 0xffff7fffdfef5fff, 0xf7bfffeffffeffff, 0xefffff7ffff80000, 0x3ffff, 0x7fffeffff7fffbff, 0xfbfffbfffbfff577, 0xfff7ffebfffbfffa, 0xef7bf7bf7ff7ff7f, 0xfefffdfefffdfef7, 0xfbdebfffeffffbfd, 0xebfffef7fffdffff, 0xdffffdffffefffff, 0xffffffffffffffff])
def rootG : ℕ := (packHex [0x2108421084210, 0x8421084210842108, 0x4210842108421084, 0x2108421084210842, 0x1084210842108421, 0x842108421084210])
lemma repeatFalse (n : ℕ) : repeatChoice n false = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change chooseOr false (repeatChoice n false) = false
    rw [ih]
    rfl
end BinarySearch
open BinarySearch

lemma sg1cut0 : ∀ e ∈ cut0, HasGrade 1 (gradedRow 1 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part0Test : face1part0.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part0 : ∀ e ∈ face1part0, HasGrade 1 (gradedRow 1 e) := addGrades face1part0Bound sg1cut0 sg1face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part1Test : face1part1.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part1 : ∀ e ∈ face1part1, HasGrade 1 (gradedRow 1 e) := addGrades face1part1Bound sg1cut0 sg1face1part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part2Test : face1part2.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part2 : ∀ e ∈ face1part2, HasGrade 1 (gradedRow 1 e) := addGrades face1part2Bound sg1cut0 sg1face1part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part3Test : face1part3.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part3 : ∀ e ∈ face1part3, HasGrade 1 (gradedRow 1 e) := addGrades face1part3Bound sg1cut0 sg1face1part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part4Test : face1part4.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part4 : ∀ e ∈ face1part4, HasGrade 1 (gradedRow 1 e) := addGrades face1part4Bound sg1cut0 sg1face1part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face1part5Test : face1part5.all (gradeTest 1 cut0) = true := by decide +kernel
lemma sg1face1part5 : ∀ e ∈ face1part5, HasGrade 1 (gradedRow 1 e) := addGrades face1part5Bound sg1cut0 sg1face1part5Test
lemma sg1cut1 : ∀ e ∈ cut1, HasGrade 1 (gradedRow 1 e) := joinGrades (joinGrades (joinGrades sg1face1part0 (joinGrades sg1face1part1 sg1face1part2)) (joinGrades sg1face1part3 (joinGrades sg1face1part4 sg1face1part5))) sg1cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part0Test : face2part0.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part0 : ∀ e ∈ face2part0, HasGrade 1 (gradedRow 1 e) := addGrades face2part0Bound sg1cut1 sg1face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part1Test : face2part1.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part1 : ∀ e ∈ face2part1, HasGrade 1 (gradedRow 1 e) := addGrades face2part1Bound sg1cut1 sg1face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part2Test : face2part2.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part2 : ∀ e ∈ face2part2, HasGrade 1 (gradedRow 1 e) := addGrades face2part2Bound sg1cut1 sg1face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part3Test : face2part3.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part3 : ∀ e ∈ face2part3, HasGrade 1 (gradedRow 1 e) := addGrades face2part3Bound sg1cut1 sg1face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part4Test : face2part4.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part4 : ∀ e ∈ face2part4, HasGrade 1 (gradedRow 1 e) := addGrades face2part4Bound sg1cut1 sg1face2part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part5Test : face2part5.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part5 : ∀ e ∈ face2part5, HasGrade 1 (gradedRow 1 e) := addGrades face2part5Bound sg1cut1 sg1face2part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part6Test : face2part6.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part6 : ∀ e ∈ face2part6, HasGrade 1 (gradedRow 1 e) := addGrades face2part6Bound sg1cut1 sg1face2part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part7Test : face2part7.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part7 : ∀ e ∈ face2part7, HasGrade 1 (gradedRow 1 e) := addGrades face2part7Bound sg1cut1 sg1face2part7Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part8Test : face2part8.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part8 : ∀ e ∈ face2part8, HasGrade 1 (gradedRow 1 e) := addGrades face2part8Bound sg1cut1 sg1face2part8Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face2part9Test : face2part9.all (gradeTest 1 cut1) = true := by decide +kernel
lemma sg1face2part9 : ∀ e ∈ face2part9, HasGrade 1 (gradedRow 1 e) := addGrades face2part9Bound sg1cut1 sg1face2part9Test
lemma sg1cut2 : ∀ e ∈ cut2, HasGrade 1 (gradedRow 1 e) := joinGrades (joinGrades (joinGrades (joinGrades sg1face2part0 sg1face2part1) (joinGrades sg1face2part2 (joinGrades sg1face2part3 sg1face2part4))) (joinGrades (joinGrades sg1face2part5 sg1face2part6) (joinGrades sg1face2part7 (joinGrades sg1face2part8 sg1face2part9)))) sg1cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face3part0Test : face3part0.all (gradeTest 1 cut2) = true := by decide +kernel
lemma sg1face3part0 : ∀ e ∈ face3part0, HasGrade 1 (gradedRow 1 e) := addGrades face3part0Bound sg1cut2 sg1face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face3part1Test : face3part1.all (gradeTest 1 cut2) = true := by decide +kernel
lemma sg1face3part1 : ∀ e ∈ face3part1, HasGrade 1 (gradedRow 1 e) := addGrades face3part1Bound sg1cut2 sg1face3part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg1face3part2Test : face3part2.all (gradeTest 1 cut2) = true := by decide +kernel
lemma sg1face3part2 : ∀ e ∈ face3part2, HasGrade 1 (gradedRow 1 e) := addGrades face3part2Bound sg1cut2 sg1face3part2Test
lemma sg1cut3 : ∀ e ∈ cut3, HasGrade 1 (gradedRow 1 e) := joinGrades (joinGrades sg1face3part0 (joinGrades sg1face3part1 sg1face3part2)) sg1cut2
def table1 := pr (cut3.map (gradedRow 1)) 0
lemma theGrades1 : ∀ e ∈ table1, HasGrade 1 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact sg1cut3 v hv
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf0 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz0 rv0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x2 0 = repeatChoice 10 (F rz0 rv0) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x2 0 = false := by
  rw [frontOriginal, gcheck1p0ConjFront]
  exact (congrArg (repeatChoice 10) leaf0).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf1 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz1 rv1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table1 0 13 1 0x2 0 = repeatChoice 9 (F rz1 rv1) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x2 0 = false := by
  rw [frontOriginal, gcheck1p0DisjFront]
  exact (congrArg (repeatChoice 9) leaf1).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p0 : BinarySearch.chk [] table1 0 13 1 0x2 0 = false := BinarySearch.binaryJoin gcheck1p0Conj gcheck1p0Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf2 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz2 rv2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x8 0 = repeatChoice 10 (F rz2 rv2) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x8 0 = false := by
  rw [frontOriginal, gcheck1p1ConjFront]
  exact (congrArg (repeatChoice 10) leaf2).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x8 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p1 : BinarySearch.chk [] table1 0 13 1 0x8 0 = false := BinarySearch.binaryJoin gcheck1p1Conj gcheck1p1Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf3 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz3 rv3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x20 0 = repeatChoice 10 (F rz3 rv3) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x20 0 = false := by
  rw [frontOriginal, gcheck1p2ConjFront]
  exact (congrArg (repeatChoice 10) leaf3).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf4 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz4 rv4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table1 0 13 1 0x20 0 = repeatChoice 9 (F rz4 rv4) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x20 0 = false := by
  rw [frontOriginal, gcheck1p2DisjFront]
  exact (congrArg (repeatChoice 9) leaf4).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p2 : BinarySearch.chk [] table1 0 13 1 0x20 0 = false := BinarySearch.binaryJoin gcheck1p2Conj gcheck1p2Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf5 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz5 rv5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x200 0 = repeatChoice 10 (F rz5 rv5) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x200 0 = false := by
  rw [frontOriginal, gcheck1p3ConjFront]
  exact (congrArg (repeatChoice 10) leaf5).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x200 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p3 : BinarySearch.chk [] table1 0 13 1 0x200 0 = false := BinarySearch.binaryJoin gcheck1p3Conj gcheck1p3Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf6 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz6 rv6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x1000 0 = repeatChoice 10 (F rz6 rv6) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x1000 0 = false := by
  rw [frontOriginal, gcheck1p4ConjFront]
  exact (congrArg (repeatChoice 10) leaf6).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf7 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz7 rv7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table1 0 13 1 0x1000 0 = repeatChoice 9 (F rz7 rv7) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x1000 0 = false := by
  rw [frontOriginal, gcheck1p4DisjFront]
  exact (congrArg (repeatChoice 9) leaf7).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p4 : BinarySearch.chk [] table1 0 13 1 0x1000 0 = false := BinarySearch.binaryJoin gcheck1p4Conj gcheck1p4Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf8 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz8 rv8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x10000 0 = repeatChoice 10 (F rz8 rv8) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x10000 0 = false := by
  rw [frontOriginal, gcheck1p5ConjFront]
  exact (congrArg (repeatChoice 10) leaf8).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf9 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz9 rv9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table1 0 13 1 0x10000 0 = repeatChoice 9 (F rz9 rv9) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x10000 0 = false := by
  rw [frontOriginal, gcheck1p5DisjFront]
  exact (congrArg (repeatChoice 9) leaf9).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p5 : BinarySearch.chk [] table1 0 13 1 0x10000 0 = false := BinarySearch.binaryJoin gcheck1p5Conj gcheck1p5Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf10 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz10 rv10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x800000 0 = repeatChoice 10 (F rz10 rv10) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x800000 0 = false := by
  rw [frontOriginal, gcheck1p6ConjFront]
  exact (congrArg (repeatChoice 10) leaf10).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x800000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p6 : BinarySearch.chk [] table1 0 13 1 0x800000 0 = false := BinarySearch.binaryJoin gcheck1p6Conj gcheck1p6Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf11 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz11 rv11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x2000000 0 = repeatChoice 10 (F rz11 rv11) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x2000000 0 = false := by
  rw [frontOriginal, gcheck1p7ConjFront]
  exact (congrArg (repeatChoice 10) leaf11).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x2000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p7 : BinarySearch.chk [] table1 0 13 1 0x2000000 0 = false := BinarySearch.binaryJoin gcheck1p7Conj gcheck1p7Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf12 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz12 rv12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x20000000 0 = repeatChoice 10 (F rz12 rv12) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x20000000 0 = false := by
  rw [frontOriginal, gcheck1p8ConjFront]
  exact (congrArg (repeatChoice 10) leaf12).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x20000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p8 : BinarySearch.chk [] table1 0 13 1 0x20000000 0 = false := BinarySearch.binaryJoin gcheck1p8Conj gcheck1p8Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf13 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz13 rv13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x100000000 0 = repeatChoice 10 (F rz13 rv13) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x100000000 0 = false := by
  rw [frontOriginal, gcheck1p9ConjFront]
  exact (congrArg (repeatChoice 10) leaf13).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf14 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz14 rv14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table1 0 13 1 0x100000000 0 = repeatChoice 9 (F rz14 rv14) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x100000000 0 = false := by
  rw [frontOriginal, gcheck1p9DisjFront]
  exact (congrArg (repeatChoice 9) leaf14).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p9 : BinarySearch.chk [] table1 0 13 1 0x100000000 0 = false := BinarySearch.binaryJoin gcheck1p9Conj gcheck1p9Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf15 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz15 rv15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p10ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x400000000 0 = repeatChoice 10 (F rz15 rv15) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p10Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x400000000 0 = false := by
  rw [frontOriginal, gcheck1p10ConjFront]
  exact (congrArg (repeatChoice 10) leaf15).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p10Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x400000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p10 : BinarySearch.chk [] table1 0 13 1 0x400000000 0 = false := BinarySearch.binaryJoin gcheck1p10Conj gcheck1p10Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf16 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz16 rv16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x1000000000 0 = repeatChoice 10 (F rz16 rv16) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck1p11ConjFront]
  exact (congrArg (repeatChoice 10) leaf16).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf17 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz17 rv17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table1 0 13 1 0x1000000000 0 = repeatChoice 9 (F rz17 rv17) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck1p11DisjFront]
  exact (congrArg (repeatChoice 9) leaf17).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p11 : BinarySearch.chk [] table1 0 13 1 0x1000000000 0 = false := BinarySearch.binaryJoin gcheck1p11Conj gcheck1p11Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf18 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz18 rv18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p12ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x800000000000 0 = repeatChoice 10 (F rz18 rv18) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p12Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x800000000000 0 = false := by
  rw [frontOriginal, gcheck1p12ConjFront]
  exact (congrArg (repeatChoice 10) leaf18).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p12Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x800000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p12 : BinarySearch.chk [] table1 0 13 1 0x800000000000 0 = false := BinarySearch.binaryJoin gcheck1p12Conj gcheck1p12Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf19 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz19 rv19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p13ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x2000000000000 0 = repeatChoice 10 (F rz19 rv19) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p13Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x2000000000000 0 = false := by
  rw [frontOriginal, gcheck1p13ConjFront]
  exact (congrArg (repeatChoice 10) leaf19).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p13Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x2000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p13 : BinarySearch.chk [] table1 0 13 1 0x2000000000000 0 = false := BinarySearch.binaryJoin gcheck1p13Conj gcheck1p13Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf20 : BinarySearch.look1 rootL rootM rootG 13 13 12 1 rz20 rv20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p14ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table1 0 13 1 0x4000000000000 0 = repeatChoice 10 (F rz20 rv20) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p14Conj : BinarySearch.binaryCheck (!·) [] table1 0 13 1 0x4000000000000 0 = false := by
  rw [frontOriginal, gcheck1p14ConjFront]
  exact (congrArg (repeatChoice 10) leaf20).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p14Disj : BinarySearch.binaryCheck id [] table1 0 13 1 0x4000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p14 : BinarySearch.chk [] table1 0 13 1 0x4000000000000 0 = false := BinarySearch.binaryJoin gcheck1p14Conj gcheck1p14Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15w0 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 0) [] table1 0 13 1 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15w1 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 1) [] table1 0 13 1 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15w2 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 2) [] table1 0 13 1 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15w3 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 3) [] table1 0 13 1 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15w4 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 4) [] table1 0 13 1 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15w5 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 5) [] table1 0 13 1 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck1p15 : BinarySearch.chk [] table1 0 13 1 0x17feadd7eedd5 1 = false := by
  rw [←BinarySearch.sliceCheck_all]
  exact BinarySearch.sliceJoin BinarySearch.allUnaryBuckets (BinarySearch.sliceJoin (fun _ => rfl) gcheck1p15w0 (BinarySearch.sliceJoin (fun _ => rfl) gcheck1p15w1 gcheck1p15w2)) (BinarySearch.sliceJoin (fun _ => rfl) gcheck1p15w3 (BinarySearch.sliceJoin (fun _ => rfl) gcheck1p15w4 gcheck1p15w5))
def gm1 : List (ℕ × ℕ) := [(0x2,0), (0x8,0), (0x20,0), (0x200,0), (0x1000,0), (0x10000,0), (0x800000,0), (0x2000000,0), (0x20000000,0), (0x100000000,0), (0x400000000,0), (0x1000000000,0), (0x800000000000,0), (0x2000000000000,0), (0x4000000000000,0), (0x17feadd7eedd5,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm1covers : mFull gm1 = true := by decide +kernel
lemma checked1 : ∀ p ∈ gm1, BinarySearch.chk [] table1 0 13 1 p.1 p.2 = false := by
  intro p hp
  simp only [gm1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact gcheck1p0
  · subst h; exact gcheck1p1
  · subst h; exact gcheck1p2
  · subst h; exact gcheck1p3
  · subst h; exact gcheck1p4
  · subst h; exact gcheck1p5
  · subst h; exact gcheck1p6
  · subst h; exact gcheck1p7
  · subst h; exact gcheck1p8
  · subst h; exact gcheck1p9
  · subst h; exact gcheck1p10
  · subst h; exact gcheck1p11
  · subst h; exact gcheck1p12
  · subst h; exact gcheck1p13
  · subst h; exact gcheck1p14
  · subst h; exact gcheck1p15
lemma invalid1 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 1 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact BinarySearch.rejectMinimum (Q := table1) (Z := 0) (L := 14) (by decide +kernel) (by decide) hk theGrades1 sw hl lower gm1 gm1covers checked1
lemma sg2cut0 : ∀ e ∈ cut0, HasGrade 2 (gradedRow 2 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part0Test : face1part0.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part0 : ∀ e ∈ face1part0, HasGrade 2 (gradedRow 2 e) := addGrades face1part0Bound sg2cut0 sg2face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part1Test : face1part1.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part1 : ∀ e ∈ face1part1, HasGrade 2 (gradedRow 2 e) := addGrades face1part1Bound sg2cut0 sg2face1part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part2Test : face1part2.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part2 : ∀ e ∈ face1part2, HasGrade 2 (gradedRow 2 e) := addGrades face1part2Bound sg2cut0 sg2face1part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part3Test : face1part3.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part3 : ∀ e ∈ face1part3, HasGrade 2 (gradedRow 2 e) := addGrades face1part3Bound sg2cut0 sg2face1part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part4Test : face1part4.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part4 : ∀ e ∈ face1part4, HasGrade 2 (gradedRow 2 e) := addGrades face1part4Bound sg2cut0 sg2face1part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face1part5Test : face1part5.all (gradeTest 2 cut0) = true := by decide +kernel
lemma sg2face1part5 : ∀ e ∈ face1part5, HasGrade 2 (gradedRow 2 e) := addGrades face1part5Bound sg2cut0 sg2face1part5Test
lemma sg2cut1 : ∀ e ∈ cut1, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades (joinGrades sg2face1part0 (joinGrades sg2face1part1 sg2face1part2)) (joinGrades sg2face1part3 (joinGrades sg2face1part4 sg2face1part5))) sg2cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part0Test : face2part0.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part0 : ∀ e ∈ face2part0, HasGrade 2 (gradedRow 2 e) := addGrades face2part0Bound sg2cut1 sg2face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part1Test : face2part1.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part1 : ∀ e ∈ face2part1, HasGrade 2 (gradedRow 2 e) := addGrades face2part1Bound sg2cut1 sg2face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part2Test : face2part2.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part2 : ∀ e ∈ face2part2, HasGrade 2 (gradedRow 2 e) := addGrades face2part2Bound sg2cut1 sg2face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part3Test : face2part3.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part3 : ∀ e ∈ face2part3, HasGrade 2 (gradedRow 2 e) := addGrades face2part3Bound sg2cut1 sg2face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part4Test : face2part4.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part4 : ∀ e ∈ face2part4, HasGrade 2 (gradedRow 2 e) := addGrades face2part4Bound sg2cut1 sg2face2part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part5Test : face2part5.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part5 : ∀ e ∈ face2part5, HasGrade 2 (gradedRow 2 e) := addGrades face2part5Bound sg2cut1 sg2face2part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part6Test : face2part6.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part6 : ∀ e ∈ face2part6, HasGrade 2 (gradedRow 2 e) := addGrades face2part6Bound sg2cut1 sg2face2part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part7Test : face2part7.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part7 : ∀ e ∈ face2part7, HasGrade 2 (gradedRow 2 e) := addGrades face2part7Bound sg2cut1 sg2face2part7Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part8Test : face2part8.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part8 : ∀ e ∈ face2part8, HasGrade 2 (gradedRow 2 e) := addGrades face2part8Bound sg2cut1 sg2face2part8Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face2part9Test : face2part9.all (gradeTest 2 cut1) = true := by decide +kernel
lemma sg2face2part9 : ∀ e ∈ face2part9, HasGrade 2 (gradedRow 2 e) := addGrades face2part9Bound sg2cut1 sg2face2part9Test
lemma sg2cut2 : ∀ e ∈ cut2, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades (joinGrades (joinGrades sg2face2part0 sg2face2part1) (joinGrades sg2face2part2 (joinGrades sg2face2part3 sg2face2part4))) (joinGrades (joinGrades sg2face2part5 sg2face2part6) (joinGrades sg2face2part7 (joinGrades sg2face2part8 sg2face2part9)))) sg2cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part0Test : face3part0.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part0 : ∀ e ∈ face3part0, HasGrade 2 (gradedRow 2 e) := addGrades face3part0Bound sg2cut2 sg2face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part1Test : face3part1.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part1 : ∀ e ∈ face3part1, HasGrade 2 (gradedRow 2 e) := addGrades face3part1Bound sg2cut2 sg2face3part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg2face3part2Test : face3part2.all (gradeTest 2 cut2) = true := by decide +kernel
lemma sg2face3part2 : ∀ e ∈ face3part2, HasGrade 2 (gradedRow 2 e) := addGrades face3part2Bound sg2cut2 sg2face3part2Test
lemma sg2cut3 : ∀ e ∈ cut3, HasGrade 2 (gradedRow 2 e) := joinGrades (joinGrades sg2face3part0 (joinGrades sg2face3part1 sg2face3part2)) sg2cut2
def table2 := pr (cut3.map (InversionFree.strengthened 2)) 0
lemma theGrades2 : ∀ e ∈ table2, HasGrade 2 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact InversionFree.strengthenGrade (sg2cut3 v hv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf21 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz21 rv0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x2 0 = repeatChoice 10 (F rz21 rv0) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x2 0 = false := by
  rw [frontOriginal, gcheck2p0ConjFront]
  exact (congrArg (repeatChoice 10) leaf21).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf22 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz22 rv1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table2 0 13 2 0x2 0 = repeatChoice 9 (F rz22 rv1) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x2 0 = false := by
  rw [frontOriginal, gcheck2p0DisjFront]
  exact (congrArg (repeatChoice 9) leaf22).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p0 : BinarySearch.chk [] table2 0 13 2 0x2 0 = false := BinarySearch.binaryJoin gcheck2p0Conj gcheck2p0Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf23 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz23 rv2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x8 0 = repeatChoice 10 (F rz23 rv2) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x8 0 = false := by
  rw [frontOriginal, gcheck2p1ConjFront]
  exact (congrArg (repeatChoice 10) leaf23).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x8 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p1 : BinarySearch.chk [] table2 0 13 2 0x8 0 = false := BinarySearch.binaryJoin gcheck2p1Conj gcheck2p1Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf24 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz24 rv3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x20 0 = repeatChoice 10 (F rz24 rv3) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x20 0 = false := by
  rw [frontOriginal, gcheck2p2ConjFront]
  exact (congrArg (repeatChoice 10) leaf24).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf25 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz25 rv4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table2 0 13 2 0x20 0 = repeatChoice 9 (F rz25 rv4) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x20 0 = false := by
  rw [frontOriginal, gcheck2p2DisjFront]
  exact (congrArg (repeatChoice 9) leaf25).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p2 : BinarySearch.chk [] table2 0 13 2 0x20 0 = false := BinarySearch.binaryJoin gcheck2p2Conj gcheck2p2Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf26 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz26 rv5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x200 0 = repeatChoice 10 (F rz26 rv5) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x200 0 = false := by
  rw [frontOriginal, gcheck2p3ConjFront]
  exact (congrArg (repeatChoice 10) leaf26).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x200 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p3 : BinarySearch.chk [] table2 0 13 2 0x200 0 = false := BinarySearch.binaryJoin gcheck2p3Conj gcheck2p3Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf27 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz27 rv6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x1000 0 = repeatChoice 10 (F rz27 rv6) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x1000 0 = false := by
  rw [frontOriginal, gcheck2p4ConjFront]
  exact (congrArg (repeatChoice 10) leaf27).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf28 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz28 rv7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table2 0 13 2 0x1000 0 = repeatChoice 9 (F rz28 rv7) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x1000 0 = false := by
  rw [frontOriginal, gcheck2p4DisjFront]
  exact (congrArg (repeatChoice 9) leaf28).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p4 : BinarySearch.chk [] table2 0 13 2 0x1000 0 = false := BinarySearch.binaryJoin gcheck2p4Conj gcheck2p4Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf29 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz29 rv8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p5ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x10000 0 = repeatChoice 10 (F rz29 rv8) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p5Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x10000 0 = false := by
  rw [frontOriginal, gcheck2p5ConjFront]
  exact (congrArg (repeatChoice 10) leaf29).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf30 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz30 rv9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p5DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table2 0 13 2 0x10000 0 = repeatChoice 9 (F rz30 rv9) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p5Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x10000 0 = false := by
  rw [frontOriginal, gcheck2p5DisjFront]
  exact (congrArg (repeatChoice 9) leaf30).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p5 : BinarySearch.chk [] table2 0 13 2 0x10000 0 = false := BinarySearch.binaryJoin gcheck2p5Conj gcheck2p5Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf31 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz31 rv10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p6ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x800000 0 = repeatChoice 10 (F rz31 rv10) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p6Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x800000 0 = false := by
  rw [frontOriginal, gcheck2p6ConjFront]
  exact (congrArg (repeatChoice 10) leaf31).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p6Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x800000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p6 : BinarySearch.chk [] table2 0 13 2 0x800000 0 = false := BinarySearch.binaryJoin gcheck2p6Conj gcheck2p6Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf32 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz32 rv11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p7ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x2000000 0 = repeatChoice 10 (F rz32 rv11) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p7Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x2000000 0 = false := by
  rw [frontOriginal, gcheck2p7ConjFront]
  exact (congrArg (repeatChoice 10) leaf32).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p7Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x2000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p7 : BinarySearch.chk [] table2 0 13 2 0x2000000 0 = false := BinarySearch.binaryJoin gcheck2p7Conj gcheck2p7Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf33 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz33 rv12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p8ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x20000000 0 = repeatChoice 10 (F rz33 rv12) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p8Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x20000000 0 = false := by
  rw [frontOriginal, gcheck2p8ConjFront]
  exact (congrArg (repeatChoice 10) leaf33).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p8Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x20000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p8 : BinarySearch.chk [] table2 0 13 2 0x20000000 0 = false := BinarySearch.binaryJoin gcheck2p8Conj gcheck2p8Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf34 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz34 rv13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p9ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x100000000 0 = repeatChoice 10 (F rz34 rv13) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p9Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x100000000 0 = false := by
  rw [frontOriginal, gcheck2p9ConjFront]
  exact (congrArg (repeatChoice 10) leaf34).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf35 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz35 rv14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p9DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table2 0 13 2 0x100000000 0 = repeatChoice 9 (F rz35 rv14) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p9Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x100000000 0 = false := by
  rw [frontOriginal, gcheck2p9DisjFront]
  exact (congrArg (repeatChoice 9) leaf35).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p9 : BinarySearch.chk [] table2 0 13 2 0x100000000 0 = false := BinarySearch.binaryJoin gcheck2p9Conj gcheck2p9Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf36 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz36 rv15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p10ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x400000000 0 = repeatChoice 10 (F rz36 rv15) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p10Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x400000000 0 = false := by
  rw [frontOriginal, gcheck2p10ConjFront]
  exact (congrArg (repeatChoice 10) leaf36).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p10Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x400000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p10 : BinarySearch.chk [] table2 0 13 2 0x400000000 0 = false := BinarySearch.binaryJoin gcheck2p10Conj gcheck2p10Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf37 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz37 rv16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p11ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x1000000000 0 = repeatChoice 10 (F rz37 rv16) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p11Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck2p11ConjFront]
  exact (congrArg (repeatChoice 10) leaf37).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf38 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz38 rv17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p11DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table2 0 13 2 0x1000000000 0 = repeatChoice 9 (F rz38 rv17) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p11Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck2p11DisjFront]
  exact (congrArg (repeatChoice 9) leaf38).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p11 : BinarySearch.chk [] table2 0 13 2 0x1000000000 0 = false := BinarySearch.binaryJoin gcheck2p11Conj gcheck2p11Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf39 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz39 rv18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p12ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x800000000000 0 = repeatChoice 10 (F rz39 rv18) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p12Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x800000000000 0 = false := by
  rw [frontOriginal, gcheck2p12ConjFront]
  exact (congrArg (repeatChoice 10) leaf39).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p12Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x800000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p12 : BinarySearch.chk [] table2 0 13 2 0x800000000000 0 = false := BinarySearch.binaryJoin gcheck2p12Conj gcheck2p12Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf40 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz40 rv19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p13ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x2000000000000 0 = repeatChoice 10 (F rz40 rv19) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p13Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x2000000000000 0 = false := by
  rw [frontOriginal, gcheck2p13ConjFront]
  exact (congrArg (repeatChoice 10) leaf40).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p13Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x2000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p13 : BinarySearch.chk [] table2 0 13 2 0x2000000000000 0 = false := BinarySearch.binaryJoin gcheck2p13Conj gcheck2p13Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf41 : BinarySearch.look1 rootL rootM rootG 13 13 12 2 rz41 rv20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p14ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table2 0 13 2 0x4000000000000 0 = repeatChoice 10 (F rz41 rv20) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p14Conj : BinarySearch.binaryCheck (!·) [] table2 0 13 2 0x4000000000000 0 = false := by
  rw [frontOriginal, gcheck2p14ConjFront]
  exact (congrArg (repeatChoice 10) leaf41).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p14Disj : BinarySearch.binaryCheck id [] table2 0 13 2 0x4000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p14 : BinarySearch.chk [] table2 0 13 2 0x4000000000000 0 = false := BinarySearch.binaryJoin gcheck2p14Conj gcheck2p14Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15w0 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 0) [] table2 0 13 2 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15w1 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 1) [] table2 0 13 2 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15w2 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 2) [] table2 0 13 2 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15w3 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 3) [] table2 0 13 2 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15w4 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 4) [] table2 0 13 2 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15w5 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 5) [] table2 0 13 2 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck2p15 : BinarySearch.chk [] table2 0 13 2 0x17feadd7eedd5 1 = false := by
  rw [←BinarySearch.sliceCheck_all]
  exact BinarySearch.sliceJoin BinarySearch.allUnaryBuckets (BinarySearch.sliceJoin (fun _ => rfl) gcheck2p15w0 (BinarySearch.sliceJoin (fun _ => rfl) gcheck2p15w1 gcheck2p15w2)) (BinarySearch.sliceJoin (fun _ => rfl) gcheck2p15w3 (BinarySearch.sliceJoin (fun _ => rfl) gcheck2p15w4 gcheck2p15w5))
def gm2 : List (ℕ × ℕ) := [(0x2,0), (0x8,0), (0x20,0), (0x200,0), (0x1000,0), (0x10000,0), (0x800000,0), (0x2000000,0), (0x20000000,0), (0x100000000,0), (0x400000000,0), (0x1000000000,0), (0x800000000000,0), (0x2000000000000,0), (0x4000000000000,0), (0x17feadd7eedd5,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm2covers : mFull gm2 = true := by decide +kernel
lemma checked2 : ∀ p ∈ gm2, BinarySearch.chk [] table2 0 13 2 p.1 p.2 = false := by
  intro p hp
  simp only [gm2, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact gcheck2p0
  · subst h; exact gcheck2p1
  · subst h; exact gcheck2p2
  · subst h; exact gcheck2p3
  · subst h; exact gcheck2p4
  · subst h; exact gcheck2p5
  · subst h; exact gcheck2p6
  · subst h; exact gcheck2p7
  · subst h; exact gcheck2p8
  · subst h; exact gcheck2p9
  · subst h; exact gcheck2p10
  · subst h; exact gcheck2p11
  · subst h; exact gcheck2p12
  · subst h; exact gcheck2p13
  · subst h; exact gcheck2p14
  · subst h; exact gcheck2p15
lemma invalid2 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 2 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact BinarySearch.rejectMinimum (Q := table2) (Z := 0) (L := 14) (by decide +kernel) (by decide) hk theGrades2 sw hl lower gm2 gm2covers checked2
lemma sg3cut0 : ∀ e ∈ cut0, HasGrade 3 (gradedRow 3 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part0Test : face1part0.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part0 : ∀ e ∈ face1part0, HasGrade 3 (gradedRow 3 e) := addGrades face1part0Bound sg3cut0 sg3face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part1Test : face1part1.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part1 : ∀ e ∈ face1part1, HasGrade 3 (gradedRow 3 e) := addGrades face1part1Bound sg3cut0 sg3face1part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part2Test : face1part2.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part2 : ∀ e ∈ face1part2, HasGrade 3 (gradedRow 3 e) := addGrades face1part2Bound sg3cut0 sg3face1part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part3Test : face1part3.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part3 : ∀ e ∈ face1part3, HasGrade 3 (gradedRow 3 e) := addGrades face1part3Bound sg3cut0 sg3face1part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part4Test : face1part4.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part4 : ∀ e ∈ face1part4, HasGrade 3 (gradedRow 3 e) := addGrades face1part4Bound sg3cut0 sg3face1part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face1part5Test : face1part5.all (gradeTest 3 cut0) = true := by decide +kernel
lemma sg3face1part5 : ∀ e ∈ face1part5, HasGrade 3 (gradedRow 3 e) := addGrades face1part5Bound sg3cut0 sg3face1part5Test
lemma sg3cut1 : ∀ e ∈ cut1, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades (joinGrades sg3face1part0 (joinGrades sg3face1part1 sg3face1part2)) (joinGrades sg3face1part3 (joinGrades sg3face1part4 sg3face1part5))) sg3cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part0Test : face2part0.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part0 : ∀ e ∈ face2part0, HasGrade 3 (gradedRow 3 e) := addGrades face2part0Bound sg3cut1 sg3face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part1Test : face2part1.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part1 : ∀ e ∈ face2part1, HasGrade 3 (gradedRow 3 e) := addGrades face2part1Bound sg3cut1 sg3face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part2Test : face2part2.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part2 : ∀ e ∈ face2part2, HasGrade 3 (gradedRow 3 e) := addGrades face2part2Bound sg3cut1 sg3face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part3Test : face2part3.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part3 : ∀ e ∈ face2part3, HasGrade 3 (gradedRow 3 e) := addGrades face2part3Bound sg3cut1 sg3face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part4Test : face2part4.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part4 : ∀ e ∈ face2part4, HasGrade 3 (gradedRow 3 e) := addGrades face2part4Bound sg3cut1 sg3face2part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part5Test : face2part5.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part5 : ∀ e ∈ face2part5, HasGrade 3 (gradedRow 3 e) := addGrades face2part5Bound sg3cut1 sg3face2part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part6Test : face2part6.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part6 : ∀ e ∈ face2part6, HasGrade 3 (gradedRow 3 e) := addGrades face2part6Bound sg3cut1 sg3face2part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part7Test : face2part7.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part7 : ∀ e ∈ face2part7, HasGrade 3 (gradedRow 3 e) := addGrades face2part7Bound sg3cut1 sg3face2part7Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part8Test : face2part8.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part8 : ∀ e ∈ face2part8, HasGrade 3 (gradedRow 3 e) := addGrades face2part8Bound sg3cut1 sg3face2part8Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face2part9Test : face2part9.all (gradeTest 3 cut1) = true := by decide +kernel
lemma sg3face2part9 : ∀ e ∈ face2part9, HasGrade 3 (gradedRow 3 e) := addGrades face2part9Bound sg3cut1 sg3face2part9Test
lemma sg3cut2 : ∀ e ∈ cut2, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades (joinGrades (joinGrades sg3face2part0 sg3face2part1) (joinGrades sg3face2part2 (joinGrades sg3face2part3 sg3face2part4))) (joinGrades (joinGrades sg3face2part5 sg3face2part6) (joinGrades sg3face2part7 (joinGrades sg3face2part8 sg3face2part9)))) sg3cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part0Test : face3part0.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part0 : ∀ e ∈ face3part0, HasGrade 3 (gradedRow 3 e) := addGrades face3part0Bound sg3cut2 sg3face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part1Test : face3part1.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part1 : ∀ e ∈ face3part1, HasGrade 3 (gradedRow 3 e) := addGrades face3part1Bound sg3cut2 sg3face3part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg3face3part2Test : face3part2.all (gradeTest 3 cut2) = true := by decide +kernel
lemma sg3face3part2 : ∀ e ∈ face3part2, HasGrade 3 (gradedRow 3 e) := addGrades face3part2Bound sg3cut2 sg3face3part2Test
lemma sg3cut3 : ∀ e ∈ cut3, HasGrade 3 (gradedRow 3 e) := joinGrades (joinGrades sg3face3part0 (joinGrades sg3face3part1 sg3face3part2)) sg3cut2
def table3 := pr (cut3.map (InversionFree.strengthened 3)) 0
lemma theGrades3 : ∀ e ∈ table3, HasGrade 3 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact InversionFree.strengthenGrade (sg3cut3 v hv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf42 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz42 rv0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x2 0 = repeatChoice 10 (F rz42 rv0) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x2 0 = false := by
  rw [frontOriginal, gcheck3p0ConjFront]
  exact (congrArg (repeatChoice 10) leaf42).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf43 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz43 rv1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table3 0 13 3 0x2 0 = repeatChoice 9 (F rz43 rv1) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x2 0 = false := by
  rw [frontOriginal, gcheck3p0DisjFront]
  exact (congrArg (repeatChoice 9) leaf43).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p0 : BinarySearch.chk [] table3 0 13 3 0x2 0 = false := BinarySearch.binaryJoin gcheck3p0Conj gcheck3p0Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf44 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz44 rv2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p1ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x8 0 = repeatChoice 10 (F rz44 rv2) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p1Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x8 0 = false := by
  rw [frontOriginal, gcheck3p1ConjFront]
  exact (congrArg (repeatChoice 10) leaf44).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p1Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x8 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p1 : BinarySearch.chk [] table3 0 13 3 0x8 0 = false := BinarySearch.binaryJoin gcheck3p1Conj gcheck3p1Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf45 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz45 rv3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p2ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x20 0 = repeatChoice 10 (F rz45 rv3) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p2Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x20 0 = false := by
  rw [frontOriginal, gcheck3p2ConjFront]
  exact (congrArg (repeatChoice 10) leaf45).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf46 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz46 rv4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p2DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table3 0 13 3 0x20 0 = repeatChoice 9 (F rz46 rv4) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p2Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x20 0 = false := by
  rw [frontOriginal, gcheck3p2DisjFront]
  exact (congrArg (repeatChoice 9) leaf46).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p2 : BinarySearch.chk [] table3 0 13 3 0x20 0 = false := BinarySearch.binaryJoin gcheck3p2Conj gcheck3p2Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf47 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz47 rv5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p3ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x200 0 = repeatChoice 10 (F rz47 rv5) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p3Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x200 0 = false := by
  rw [frontOriginal, gcheck3p3ConjFront]
  exact (congrArg (repeatChoice 10) leaf47).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p3Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x200 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p3 : BinarySearch.chk [] table3 0 13 3 0x200 0 = false := BinarySearch.binaryJoin gcheck3p3Conj gcheck3p3Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf48 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz48 rv6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p4ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x1000 0 = repeatChoice 10 (F rz48 rv6) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p4Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x1000 0 = false := by
  rw [frontOriginal, gcheck3p4ConjFront]
  exact (congrArg (repeatChoice 10) leaf48).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf49 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz49 rv7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p4DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table3 0 13 3 0x1000 0 = repeatChoice 9 (F rz49 rv7) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p4Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x1000 0 = false := by
  rw [frontOriginal, gcheck3p4DisjFront]
  exact (congrArg (repeatChoice 9) leaf49).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p4 : BinarySearch.chk [] table3 0 13 3 0x1000 0 = false := BinarySearch.binaryJoin gcheck3p4Conj gcheck3p4Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf50 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz50 rv8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p5ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x10000 0 = repeatChoice 10 (F rz50 rv8) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p5Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x10000 0 = false := by
  rw [frontOriginal, gcheck3p5ConjFront]
  exact (congrArg (repeatChoice 10) leaf50).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf51 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz51 rv9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p5DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table3 0 13 3 0x10000 0 = repeatChoice 9 (F rz51 rv9) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p5Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x10000 0 = false := by
  rw [frontOriginal, gcheck3p5DisjFront]
  exact (congrArg (repeatChoice 9) leaf51).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p5 : BinarySearch.chk [] table3 0 13 3 0x10000 0 = false := BinarySearch.binaryJoin gcheck3p5Conj gcheck3p5Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf52 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz52 rv10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p6ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x800000 0 = repeatChoice 10 (F rz52 rv10) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p6Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x800000 0 = false := by
  rw [frontOriginal, gcheck3p6ConjFront]
  exact (congrArg (repeatChoice 10) leaf52).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p6Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x800000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p6 : BinarySearch.chk [] table3 0 13 3 0x800000 0 = false := BinarySearch.binaryJoin gcheck3p6Conj gcheck3p6Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf53 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz53 rv11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p7ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x2000000 0 = repeatChoice 10 (F rz53 rv11) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p7Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x2000000 0 = false := by
  rw [frontOriginal, gcheck3p7ConjFront]
  exact (congrArg (repeatChoice 10) leaf53).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p7Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x2000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p7 : BinarySearch.chk [] table3 0 13 3 0x2000000 0 = false := BinarySearch.binaryJoin gcheck3p7Conj gcheck3p7Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf54 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz54 rv12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p8ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x20000000 0 = repeatChoice 10 (F rz54 rv12) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p8Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x20000000 0 = false := by
  rw [frontOriginal, gcheck3p8ConjFront]
  exact (congrArg (repeatChoice 10) leaf54).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p8Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x20000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p8 : BinarySearch.chk [] table3 0 13 3 0x20000000 0 = false := BinarySearch.binaryJoin gcheck3p8Conj gcheck3p8Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf55 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz55 rv13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p9ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x100000000 0 = repeatChoice 10 (F rz55 rv13) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p9Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x100000000 0 = false := by
  rw [frontOriginal, gcheck3p9ConjFront]
  exact (congrArg (repeatChoice 10) leaf55).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf56 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz56 rv14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p9DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table3 0 13 3 0x100000000 0 = repeatChoice 9 (F rz56 rv14) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p9Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x100000000 0 = false := by
  rw [frontOriginal, gcheck3p9DisjFront]
  exact (congrArg (repeatChoice 9) leaf56).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p9 : BinarySearch.chk [] table3 0 13 3 0x100000000 0 = false := BinarySearch.binaryJoin gcheck3p9Conj gcheck3p9Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf57 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz57 rv15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p10ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x400000000 0 = repeatChoice 10 (F rz57 rv15) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p10Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x400000000 0 = false := by
  rw [frontOriginal, gcheck3p10ConjFront]
  exact (congrArg (repeatChoice 10) leaf57).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p10Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x400000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p10 : BinarySearch.chk [] table3 0 13 3 0x400000000 0 = false := BinarySearch.binaryJoin gcheck3p10Conj gcheck3p10Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf58 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz58 rv16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p11ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x1000000000 0 = repeatChoice 10 (F rz58 rv16) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p11Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck3p11ConjFront]
  exact (congrArg (repeatChoice 10) leaf58).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf59 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz59 rv17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p11DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table3 0 13 3 0x1000000000 0 = repeatChoice 9 (F rz59 rv17) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p11Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck3p11DisjFront]
  exact (congrArg (repeatChoice 9) leaf59).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p11 : BinarySearch.chk [] table3 0 13 3 0x1000000000 0 = false := BinarySearch.binaryJoin gcheck3p11Conj gcheck3p11Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf60 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz60 rv18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p12ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x800000000000 0 = repeatChoice 10 (F rz60 rv18) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p12Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x800000000000 0 = false := by
  rw [frontOriginal, gcheck3p12ConjFront]
  exact (congrArg (repeatChoice 10) leaf60).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p12Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x800000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p12 : BinarySearch.chk [] table3 0 13 3 0x800000000000 0 = false := BinarySearch.binaryJoin gcheck3p12Conj gcheck3p12Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf61 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz61 rv19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p13ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x2000000000000 0 = repeatChoice 10 (F rz61 rv19) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p13Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x2000000000000 0 = false := by
  rw [frontOriginal, gcheck3p13ConjFront]
  exact (congrArg (repeatChoice 10) leaf61).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p13Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x2000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p13 : BinarySearch.chk [] table3 0 13 3 0x2000000000000 0 = false := BinarySearch.binaryJoin gcheck3p13Conj gcheck3p13Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf62 : BinarySearch.look1 rootL rootM rootG 13 13 12 3 rz62 rv20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p14ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table3 0 13 3 0x4000000000000 0 = repeatChoice 10 (F rz62 rv20) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p14Conj : BinarySearch.binaryCheck (!·) [] table3 0 13 3 0x4000000000000 0 = false := by
  rw [frontOriginal, gcheck3p14ConjFront]
  exact (congrArg (repeatChoice 10) leaf62).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p14Disj : BinarySearch.binaryCheck id [] table3 0 13 3 0x4000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p14 : BinarySearch.chk [] table3 0 13 3 0x4000000000000 0 = false := BinarySearch.binaryJoin gcheck3p14Conj gcheck3p14Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15w0 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 0) [] table3 0 13 3 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15w1 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 1) [] table3 0 13 3 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15w2 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 2) [] table3 0 13 3 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15w3 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 3) [] table3 0 13 3 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15w4 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 4) [] table3 0 13 3 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15w5 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 5) [] table3 0 13 3 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck3p15 : BinarySearch.chk [] table3 0 13 3 0x17feadd7eedd5 1 = false := by
  rw [←BinarySearch.sliceCheck_all]
  exact BinarySearch.sliceJoin BinarySearch.allUnaryBuckets (BinarySearch.sliceJoin (fun _ => rfl) gcheck3p15w0 (BinarySearch.sliceJoin (fun _ => rfl) gcheck3p15w1 gcheck3p15w2)) (BinarySearch.sliceJoin (fun _ => rfl) gcheck3p15w3 (BinarySearch.sliceJoin (fun _ => rfl) gcheck3p15w4 gcheck3p15w5))
def gm3 : List (ℕ × ℕ) := [(0x2,0), (0x8,0), (0x20,0), (0x200,0), (0x1000,0), (0x10000,0), (0x800000,0), (0x2000000,0), (0x20000000,0), (0x100000000,0), (0x400000000,0), (0x1000000000,0), (0x800000000000,0), (0x2000000000000,0), (0x4000000000000,0), (0x17feadd7eedd5,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm3covers : mFull gm3 = true := by decide +kernel
lemma checked3 : ∀ p ∈ gm3, BinarySearch.chk [] table3 0 13 3 p.1 p.2 = false := by
  intro p hp
  simp only [gm3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact gcheck3p0
  · subst h; exact gcheck3p1
  · subst h; exact gcheck3p2
  · subst h; exact gcheck3p3
  · subst h; exact gcheck3p4
  · subst h; exact gcheck3p5
  · subst h; exact gcheck3p6
  · subst h; exact gcheck3p7
  · subst h; exact gcheck3p8
  · subst h; exact gcheck3p9
  · subst h; exact gcheck3p10
  · subst h; exact gcheck3p11
  · subst h; exact gcheck3p12
  · subst h; exact gcheck3p13
  · subst h; exact gcheck3p14
  · subst h; exact gcheck3p15
lemma invalid3 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 3 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact BinarySearch.rejectMinimum (Q := table3) (Z := 0) (L := 14) (by decide +kernel) (by decide) hk theGrades3 sw hl lower gm3 gm3covers checked3
lemma sg4cut0 : ∀ e ∈ cut0, HasGrade 4 (gradedRow 4 e) := by simp [cut0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face1part0Test : face1part0.all (gradeTest 4 cut0) = true := by decide +kernel
lemma sg4face1part0 : ∀ e ∈ face1part0, HasGrade 4 (gradedRow 4 e) := addGrades face1part0Bound sg4cut0 sg4face1part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face1part1Test : face1part1.all (gradeTest 4 cut0) = true := by decide +kernel
lemma sg4face1part1 : ∀ e ∈ face1part1, HasGrade 4 (gradedRow 4 e) := addGrades face1part1Bound sg4cut0 sg4face1part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face1part2Test : face1part2.all (gradeTest 4 cut0) = true := by decide +kernel
lemma sg4face1part2 : ∀ e ∈ face1part2, HasGrade 4 (gradedRow 4 e) := addGrades face1part2Bound sg4cut0 sg4face1part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face1part3Test : face1part3.all (gradeTest 4 cut0) = true := by decide +kernel
lemma sg4face1part3 : ∀ e ∈ face1part3, HasGrade 4 (gradedRow 4 e) := addGrades face1part3Bound sg4cut0 sg4face1part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face1part4Test : face1part4.all (gradeTest 4 cut0) = true := by decide +kernel
lemma sg4face1part4 : ∀ e ∈ face1part4, HasGrade 4 (gradedRow 4 e) := addGrades face1part4Bound sg4cut0 sg4face1part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face1part5Test : face1part5.all (gradeTest 4 cut0) = true := by decide +kernel
lemma sg4face1part5 : ∀ e ∈ face1part5, HasGrade 4 (gradedRow 4 e) := addGrades face1part5Bound sg4cut0 sg4face1part5Test
lemma sg4cut1 : ∀ e ∈ cut1, HasGrade 4 (gradedRow 4 e) := joinGrades (joinGrades (joinGrades sg4face1part0 (joinGrades sg4face1part1 sg4face1part2)) (joinGrades sg4face1part3 (joinGrades sg4face1part4 sg4face1part5))) sg4cut0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part0Test : face2part0.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part0 : ∀ e ∈ face2part0, HasGrade 4 (gradedRow 4 e) := addGrades face2part0Bound sg4cut1 sg4face2part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part1Test : face2part1.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part1 : ∀ e ∈ face2part1, HasGrade 4 (gradedRow 4 e) := addGrades face2part1Bound sg4cut1 sg4face2part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part2Test : face2part2.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part2 : ∀ e ∈ face2part2, HasGrade 4 (gradedRow 4 e) := addGrades face2part2Bound sg4cut1 sg4face2part2Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part3Test : face2part3.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part3 : ∀ e ∈ face2part3, HasGrade 4 (gradedRow 4 e) := addGrades face2part3Bound sg4cut1 sg4face2part3Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part4Test : face2part4.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part4 : ∀ e ∈ face2part4, HasGrade 4 (gradedRow 4 e) := addGrades face2part4Bound sg4cut1 sg4face2part4Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part5Test : face2part5.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part5 : ∀ e ∈ face2part5, HasGrade 4 (gradedRow 4 e) := addGrades face2part5Bound sg4cut1 sg4face2part5Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part6Test : face2part6.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part6 : ∀ e ∈ face2part6, HasGrade 4 (gradedRow 4 e) := addGrades face2part6Bound sg4cut1 sg4face2part6Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part7Test : face2part7.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part7 : ∀ e ∈ face2part7, HasGrade 4 (gradedRow 4 e) := addGrades face2part7Bound sg4cut1 sg4face2part7Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part8Test : face2part8.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part8 : ∀ e ∈ face2part8, HasGrade 4 (gradedRow 4 e) := addGrades face2part8Bound sg4cut1 sg4face2part8Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face2part9Test : face2part9.all (gradeTest 4 cut1) = true := by decide +kernel
lemma sg4face2part9 : ∀ e ∈ face2part9, HasGrade 4 (gradedRow 4 e) := addGrades face2part9Bound sg4cut1 sg4face2part9Test
lemma sg4cut2 : ∀ e ∈ cut2, HasGrade 4 (gradedRow 4 e) := joinGrades (joinGrades (joinGrades (joinGrades sg4face2part0 sg4face2part1) (joinGrades sg4face2part2 (joinGrades sg4face2part3 sg4face2part4))) (joinGrades (joinGrades sg4face2part5 sg4face2part6) (joinGrades sg4face2part7 (joinGrades sg4face2part8 sg4face2part9)))) sg4cut1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face3part0Test : face3part0.all (gradeTest 4 cut2) = true := by decide +kernel
lemma sg4face3part0 : ∀ e ∈ face3part0, HasGrade 4 (gradedRow 4 e) := addGrades face3part0Bound sg4cut2 sg4face3part0Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face3part1Test : face3part1.all (gradeTest 4 cut2) = true := by decide +kernel
lemma sg4face3part1 : ∀ e ∈ face3part1, HasGrade 4 (gradedRow 4 e) := addGrades face3part1Bound sg4cut2 sg4face3part1Test
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sg4face3part2Test : face3part2.all (gradeTest 4 cut2) = true := by decide +kernel
lemma sg4face3part2 : ∀ e ∈ face3part2, HasGrade 4 (gradedRow 4 e) := addGrades face3part2Bound sg4cut2 sg4face3part2Test
lemma sg4cut3 : ∀ e ∈ cut3, HasGrade 4 (gradedRow 4 e) := joinGrades (joinGrades sg4face3part0 (joinGrades sg4face3part1 sg4face3part2)) sg4cut2
def table4 := pr (cut3.map (InversionFree.strengthened 4)) 0
lemma theGrades4 : ∀ e ∈ table4, HasGrade 4 e := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter he)
  exact InversionFree.strengthenGrade (sg4cut3 v hv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf63 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz63 rv0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x2 0 = repeatChoice 10 (F rz63 rv0) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x2 0 = false := by
  rw [frontOriginal, gcheck4p0ConjFront]
  exact (congrArg (repeatChoice 10) leaf63).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf64 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz64 rv1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table4 0 13 4 0x2 0 = repeatChoice 9 (F rz64 rv1) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x2 0 = false := by
  rw [frontOriginal, gcheck4p0DisjFront]
  exact (congrArg (repeatChoice 9) leaf64).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p0 : BinarySearch.chk [] table4 0 13 4 0x2 0 = false := BinarySearch.binaryJoin gcheck4p0Conj gcheck4p0Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf65 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz65 rv2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p1ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x8 0 = repeatChoice 10 (F rz65 rv2) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p1Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x8 0 = false := by
  rw [frontOriginal, gcheck4p1ConjFront]
  exact (congrArg (repeatChoice 10) leaf65).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p1Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x8 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p1 : BinarySearch.chk [] table4 0 13 4 0x8 0 = false := BinarySearch.binaryJoin gcheck4p1Conj gcheck4p1Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf66 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz66 rv3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p2ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x20 0 = repeatChoice 10 (F rz66 rv3) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p2Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x20 0 = false := by
  rw [frontOriginal, gcheck4p2ConjFront]
  exact (congrArg (repeatChoice 10) leaf66).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf67 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz67 rv4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p2DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table4 0 13 4 0x20 0 = repeatChoice 9 (F rz67 rv4) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p2Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x20 0 = false := by
  rw [frontOriginal, gcheck4p2DisjFront]
  exact (congrArg (repeatChoice 9) leaf67).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p2 : BinarySearch.chk [] table4 0 13 4 0x20 0 = false := BinarySearch.binaryJoin gcheck4p2Conj gcheck4p2Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf68 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz68 rv5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p3ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x200 0 = repeatChoice 10 (F rz68 rv5) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p3Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x200 0 = false := by
  rw [frontOriginal, gcheck4p3ConjFront]
  exact (congrArg (repeatChoice 10) leaf68).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p3Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x200 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p3 : BinarySearch.chk [] table4 0 13 4 0x200 0 = false := BinarySearch.binaryJoin gcheck4p3Conj gcheck4p3Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf69 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz69 rv6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p4ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x1000 0 = repeatChoice 10 (F rz69 rv6) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p4Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x1000 0 = false := by
  rw [frontOriginal, gcheck4p4ConjFront]
  exact (congrArg (repeatChoice 10) leaf69).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf70 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz70 rv7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p4DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table4 0 13 4 0x1000 0 = repeatChoice 9 (F rz70 rv7) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p4Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x1000 0 = false := by
  rw [frontOriginal, gcheck4p4DisjFront]
  exact (congrArg (repeatChoice 9) leaf70).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p4 : BinarySearch.chk [] table4 0 13 4 0x1000 0 = false := BinarySearch.binaryJoin gcheck4p4Conj gcheck4p4Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf71 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz71 rv8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p5ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x10000 0 = repeatChoice 10 (F rz71 rv8) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p5Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x10000 0 = false := by
  rw [frontOriginal, gcheck4p5ConjFront]
  exact (congrArg (repeatChoice 10) leaf71).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf72 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz72 rv9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p5DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table4 0 13 4 0x10000 0 = repeatChoice 9 (F rz72 rv9) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p5Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x10000 0 = false := by
  rw [frontOriginal, gcheck4p5DisjFront]
  exact (congrArg (repeatChoice 9) leaf72).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p5 : BinarySearch.chk [] table4 0 13 4 0x10000 0 = false := BinarySearch.binaryJoin gcheck4p5Conj gcheck4p5Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf73 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz73 rv10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p6ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x800000 0 = repeatChoice 10 (F rz73 rv10) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p6Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x800000 0 = false := by
  rw [frontOriginal, gcheck4p6ConjFront]
  exact (congrArg (repeatChoice 10) leaf73).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p6Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x800000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p6 : BinarySearch.chk [] table4 0 13 4 0x800000 0 = false := BinarySearch.binaryJoin gcheck4p6Conj gcheck4p6Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf74 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz74 rv11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p7ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x2000000 0 = repeatChoice 10 (F rz74 rv11) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p7Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x2000000 0 = false := by
  rw [frontOriginal, gcheck4p7ConjFront]
  exact (congrArg (repeatChoice 10) leaf74).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p7Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x2000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p7 : BinarySearch.chk [] table4 0 13 4 0x2000000 0 = false := BinarySearch.binaryJoin gcheck4p7Conj gcheck4p7Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf75 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz75 rv12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p8ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x20000000 0 = repeatChoice 10 (F rz75 rv12) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p8Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x20000000 0 = false := by
  rw [frontOriginal, gcheck4p8ConjFront]
  exact (congrArg (repeatChoice 10) leaf75).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p8Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x20000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p8 : BinarySearch.chk [] table4 0 13 4 0x20000000 0 = false := BinarySearch.binaryJoin gcheck4p8Conj gcheck4p8Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf76 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz76 rv13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p9ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x100000000 0 = repeatChoice 10 (F rz76 rv13) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p9Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x100000000 0 = false := by
  rw [frontOriginal, gcheck4p9ConjFront]
  exact (congrArg (repeatChoice 10) leaf76).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf77 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz77 rv14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p9DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table4 0 13 4 0x100000000 0 = repeatChoice 9 (F rz77 rv14) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p9Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x100000000 0 = false := by
  rw [frontOriginal, gcheck4p9DisjFront]
  exact (congrArg (repeatChoice 9) leaf77).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p9 : BinarySearch.chk [] table4 0 13 4 0x100000000 0 = false := BinarySearch.binaryJoin gcheck4p9Conj gcheck4p9Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf78 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz78 rv15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p10ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x400000000 0 = repeatChoice 10 (F rz78 rv15) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p10Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x400000000 0 = false := by
  rw [frontOriginal, gcheck4p10ConjFront]
  exact (congrArg (repeatChoice 10) leaf78).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p10Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x400000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p10 : BinarySearch.chk [] table4 0 13 4 0x400000000 0 = false := BinarySearch.binaryJoin gcheck4p10Conj gcheck4p10Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf79 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz79 rv16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p11ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x1000000000 0 = repeatChoice 10 (F rz79 rv16) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p11Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck4p11ConjFront]
  exact (congrArg (repeatChoice 10) leaf79).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf80 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz80 rv17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p11DisjFront (F : ℕ → List W → Bool) : frontCheck F id [] table4 0 13 4 0x1000000000 0 = repeatChoice 9 (F rz80 rv17) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p11Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x1000000000 0 = false := by
  rw [frontOriginal, gcheck4p11DisjFront]
  exact (congrArg (repeatChoice 9) leaf80).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p11 : BinarySearch.chk [] table4 0 13 4 0x1000000000 0 = false := BinarySearch.binaryJoin gcheck4p11Conj gcheck4p11Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf81 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz81 rv18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p12ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x800000000000 0 = repeatChoice 10 (F rz81 rv18) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p12Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x800000000000 0 = false := by
  rw [frontOriginal, gcheck4p12ConjFront]
  exact (congrArg (repeatChoice 10) leaf81).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p12Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x800000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p12 : BinarySearch.chk [] table4 0 13 4 0x800000000000 0 = false := BinarySearch.binaryJoin gcheck4p12Conj gcheck4p12Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf82 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz82 rv19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p13ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x2000000000000 0 = repeatChoice 10 (F rz82 rv19) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p13Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x2000000000000 0 = false := by
  rw [frontOriginal, gcheck4p13ConjFront]
  exact (congrArg (repeatChoice 10) leaf82).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p13Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x2000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p13 : BinarySearch.chk [] table4 0 13 4 0x2000000000000 0 = false := BinarySearch.binaryJoin gcheck4p13Conj gcheck4p13Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf83 : BinarySearch.look1 rootL rootM rootG 13 13 12 4 rz83 rv20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p14ConjFront (F : ℕ → List W → Bool) : frontCheck F (!·) [] table4 0 13 4 0x4000000000000 0 = repeatChoice 10 (F rz83 rv20) := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p14Conj : BinarySearch.binaryCheck (!·) [] table4 0 13 4 0x4000000000000 0 = false := by
  rw [frontOriginal, gcheck4p14ConjFront]
  exact (congrArg (repeatChoice 10) leaf83).trans (repeatFalse _)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p14Disj : BinarySearch.binaryCheck id [] table4 0 13 4 0x4000000000000 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p14 : BinarySearch.chk [] table4 0 13 4 0x4000000000000 0 = false := BinarySearch.binaryJoin gcheck4p14Conj gcheck4p14Disj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15w0 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 0) [] table4 0 13 4 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15w1 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 1) [] table4 0 13 4 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15w2 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 2) [] table4 0 13 4 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15w3 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 3) [] table4 0 13 4 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15w4 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 4) [] table4 0 13 4 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15w5 : BinarySearch.sliceCheck (BinarySearch.unaryBucket 5) [] table4 0 13 4 0x17feadd7eedd5 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck4p15 : BinarySearch.chk [] table4 0 13 4 0x17feadd7eedd5 1 = false := by
  rw [←BinarySearch.sliceCheck_all]
  exact BinarySearch.sliceJoin BinarySearch.allUnaryBuckets (BinarySearch.sliceJoin (fun _ => rfl) gcheck4p15w0 (BinarySearch.sliceJoin (fun _ => rfl) gcheck4p15w1 gcheck4p15w2)) (BinarySearch.sliceJoin (fun _ => rfl) gcheck4p15w3 (BinarySearch.sliceJoin (fun _ => rfl) gcheck4p15w4 gcheck4p15w5))
def gm4 : List (ℕ × ℕ) := [(0x2,0), (0x8,0), (0x20,0), (0x200,0), (0x1000,0), (0x10000,0), (0x800000,0), (0x2000000,0), (0x20000000,0), (0x100000000,0), (0x400000000,0), (0x1000000000,0), (0x800000000000,0), (0x2000000000000,0), (0x4000000000000,0), (0x17feadd7eedd5,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm4covers : mFull gm4 = true := by decide +kernel
lemma checked4 : ∀ p ∈ gm4, BinarySearch.chk [] table4 0 13 4 p.1 p.2 = false := by
  intro p hp
  simp only [gm4, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact gcheck4p0
  · subst h; exact gcheck4p1
  · subst h; exact gcheck4p2
  · subst h; exact gcheck4p3
  · subst h; exact gcheck4p4
  · subst h; exact gcheck4p5
  · subst h; exact gcheck4p6
  · subst h; exact gcheck4p7
  · subst h; exact gcheck4p8
  · subst h; exact gcheck4p9
  · subst h; exact gcheck4p10
  · subst h; exact gcheck4p11
  · subst h; exact gcheck4p12
  · subst h; exact gcheck4p13
  · subst h; exact gcheck4p14
  · subst h; exact gcheck4p15
lemma invalid4 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 4 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact BinarySearch.rejectMinimum (Q := table4) (Z := 0) (L := 14) (by decide +kernel) (by decide) hk theGrades4 sw hl lower gm4 gm4covers checked4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck5p0 : chk [] (pr cut3 0) 0 13 5 0x0 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck5p1 : chk [] (pr cut3 0) 0 13 5 0x7ffffffffffff 0 = false := by decide +kernel
def gm5 : List (ℕ × ℕ) := [(0x0,1), (0x7ffffffffffff,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm5covers : mFull gm5 = true := by decide +kernel
lemma checked5 : ∀ p ∈ gm5, chk [] (pr cut3 0) 0 13 5 p.1 p.2 = false := by
  intro p hp
  simp only [gm5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst h; exact gcheck5p0
  · subst h; exact gcheck5p1
lemma invalid5 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 5 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm5, gm5covers, checked5⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck6p0 : chk [] (pr cut3 0) 0 13 6 0x0 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck6p1 : chk [] (pr cut3 0) 0 13 6 0x7ffffffffffff 0 = false := by decide +kernel
def gm6 : List (ℕ × ℕ) := [(0x0,1), (0x7ffffffffffff,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm6covers : mFull gm6 = true := by decide +kernel
lemma checked6 : ∀ p ∈ gm6, chk [] (pr cut3 0) 0 13 6 p.1 p.2 = false := by
  intro p hp
  simp only [gm6, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst h; exact gcheck6p0
  · subst h; exact gcheck6p1
lemma invalid6 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 6 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm6, gm6covers, checked6⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck7p0 : chk [] (pr cut3 0) 0 13 7 0x7ffffffffffff 1 = false := by decide +kernel
def gm7 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm7covers : mFull gm7 = true := by decide +kernel
lemma checked7 : ∀ p ∈ gm7, chk [] (pr cut3 0) 0 13 7 p.1 p.2 = false := by
  intro p hp
  simp only [gm7, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck7p0
lemma invalid7 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 7 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm7, gm7covers, checked7⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck8p0 : chk [] (pr cut3 0) 0 13 8 0x7ffffffffffff 1 = false := by decide +kernel
def gm8 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm8covers : mFull gm8 = true := by decide +kernel
lemma checked8 : ∀ p ∈ gm8, chk [] (pr cut3 0) 0 13 8 p.1 p.2 = false := by
  intro p hp
  simp only [gm8, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck8p0
lemma invalid8 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 8 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm8, gm8covers, checked8⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck9p0 : chk [] (pr cut3 0) 0 13 9 0x7ffffffffffff 1 = false := by decide +kernel
def gm9 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm9covers : mFull gm9 = true := by decide +kernel
lemma checked9 : ∀ p ∈ gm9, chk [] (pr cut3 0) 0 13 9 p.1 p.2 = false := by
  intro p hp
  simp only [gm9, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck9p0
lemma invalid9 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 9 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm9, gm9covers, checked9⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck10p0 : chk [] (pr cut3 0) 0 13 10 0x7ffffffffffff 1 = false := by decide +kernel
def gm10 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm10covers : mFull gm10 = true := by decide +kernel
lemma checked10 : ∀ p ∈ gm10, chk [] (pr cut3 0) 0 13 10 p.1 p.2 = false := by
  intro p hp
  simp only [gm10, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck10p0
lemma invalid10 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 10 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm10, gm10covers, checked10⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck11p0 : chk [] (pr cut3 0) 0 13 11 0x7ffffffffffff 1 = false := by decide +kernel
def gm11 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm11covers : mFull gm11 = true := by decide +kernel
lemma checked11 : ∀ p ∈ gm11, chk [] (pr cut3 0) 0 13 11 p.1 p.2 = false := by
  intro p hp
  simp only [gm11, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck11p0
lemma invalid11 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 11 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm11, gm11covers, checked11⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck12p0 : chk [] (pr cut3 0) 0 13 12 0x7ffffffffffff 1 = false := by decide +kernel
def gm12 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm12covers : mFull gm12 = true := by decide +kernel
lemma checked12 : ∀ p ∈ gm12, chk [] (pr cut3 0) 0 13 12 p.1 p.2 = false := by
  intro p hp
  simp only [gm12, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck12p0
lemma invalid12 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 12 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm12, gm12covers, checked12⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gcheck13p0 : chk [] (pr cut3 0) 0 13 13 0x7ffffffffffff 1 = false := by decide +kernel
def gm13 : List (ℕ × ℕ) := [(0x7ffffffffffff,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gm13covers : mFull gm13 = true := by decide +kernel
lemma checked13 : ∀ p ∈ gm13, chk [] (pr cut3 0) 0 13 13 p.1 p.2 = false := by
  intro p hp
  simp only [gm13, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  subst p; exact gcheck13p0
lemma invalid13 {k : ℕ} {S : Finset ℕ} (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k 13 S) (hk : k < 14)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  exact imp_of_live (Q := (pr cut3 0)) (Z := 0) (E := []) (L := 14) (Or.inl rfl) (by decide +kernel) (by decide) (fun e he => bounds3 e (List.mem_of_mem_filter he)) hk (fun x hx => Or.inl (sw hx)) hl lower (Or.inr ⟨gm13, gm13covers, checked13⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rejectPositiveMinimum {k t : ℕ} {S : Finset ℕ} (hk : k < 14) (ht1 : 1 ≤ t)
    (sw : (S : Set ℕ) ⊆ WZ [] 0) (hl : Live Z0 (mz 0) (tz 0) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz 0) (tz 0) j (C (mz 0) (WZ [] 0))) : False := by
  have hm : Min Z0 (mz 0) (tz 0) k t S :=
    ⟨hl, fun q hq so => lower q hq (so.mono le_rfl (C_mono sw))⟩
  have count : t ≤ k := hm.size.2
  have top : t ≤ 13 := by omega
  interval_cases t
  · exact invalid1 sw hl hk lower
  · exact invalid2 sw hl hk lower
  · exact invalid3 sw hl hk lower
  · exact invalid4 sw hl hk lower
  · exact invalid5 sw hl hk lower
  · exact invalid6 sw hl hk lower
  · exact invalid7 sw hl hk lower
  · exact invalid8 sw hl hk lower
  · exact invalid9 sw hl hk lower
  · exact invalid10 sw hl hk lower
  · exact invalid11 sw hl hk lower
  · exact invalid12 sw hl hk lower
  · exact invalid13 sw hl hk lower
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 6 → Bool) : Bool := ((((((((((((x 0 && x 1) && x 2) || ((x 0 && x 1) && x 3)) || ((x 0 && x 2) && x 3)) || ((x 1 && x 2) && x 3)) || ((x 0 && x 1) && x 4)) || ((x 0 && x 3) && x 4)) || ((x 0 && x 1) && x 5)) || ((x 0 && x 2) && x 5)) || (((x 1 && x 2) && x 4) && x 5)) || (((x 1 && x 3) && x 4) && x 5)) || (((x 2 && x 3) && x 4) && x 5))
def EF : ℕ := ((((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 2 0) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 3 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 1 0) &&& rawP.getD 5 0)) ||| ((rawP.getD 0 0 &&& rawP.getD 2 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 2 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 1 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0)) ||| (((rawP.getD 2 0 &&& rawP.getD 3 0) &&& rawP.getD 4 0) &&& rawP.getD 5 0))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 6 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 6 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 6 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 6 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 6 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩

section sixin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target : (Fin 6 → Bool) → Bool := fun x => Nat.testBit (4276676776 * 2 ^ 32 + 3934840960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem f_target : ∀ x : Fin 6 → Bool, f x = target x := by
  decide +kernel

def isavitaWitness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [13, 18]⟩], 19⟩

theorem witness_mono : Monotone2 isavitaWitness := by
  simp [Monotone2, isavitaWitness]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, isavitaWitness.eval (List.ofFn x) = target x := by
  decide +kernel

namespace Extraction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma wireIndex {w : List ℕ} {a : ℕ} (h : a ∈ w) : ∃ i, w.getD i 0 = a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  exact ⟨i, by rw [List.getD_eq_getElem?_getD, hi]; rfl⟩

lemma compileLive {R : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (live : Live R m T k t S) :
    t = 0 → ∀ words : List ℕ, (∀ w ∈ S, w ∈ words) →
    ∃ gs : List Gate, gs.length = k ∧ Monotone2 ⟨gs, 0⟩ ∧ T ∈ ex m gs words := by
  induction live with
  | stop =>
    intro _ words contains
    exact ⟨[], rfl, by simp [Monotone2], contains T (by simp)⟩
  | un _ _ => intro impossible; omega
  | @bi k t d a b U _ _ _ ih =>
    intro hz words contains
    obtain ⟨ia, ha⟩ := wireIndex (contains a (by simp))
    obtain ⟨ib, hb⟩ := wireIndex (contains b (by simp))
    let g : Gate := ⟨bif d then .or else .and, [ia, ib]⟩
    have hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
      cases d <;> simp [g]
    have evalGate : gv m words g = op d a b := by
      cases d with
      | false =>
        change words.getD ia 0 &&& words.getD ib 0 = a &&& b
        rw [ha, hb]
      | true =>
        change words.getD ia 0 ||| words.getD ib 0 = a ||| b
        rw [ha, hb]
    obtain ⟨gs, hlen, mono, out⟩ := ih hz (words ++ [gv m words g]) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hu
      · simp [evalGate]
      · exact List.mem_append_left _ (contains x (by simp [hu])))
    refine ⟨g :: gs, by simp [hlen], ?_, out⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | hr
    · exact hg
    · exact mono e hr

def bitIndex (x : Fin 6 → Bool) : ℕ := ∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma rawBit : ∀ (x : Fin 6 → Bool) (i : Fin 6), (rawP.getD i.val 0).testBit (bitIndex x) = x i := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma maskBit : ∀ x : Fin 6 → Bool, (mz 0).testBit (bitIndex x) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma targetBit : ∀ x : Fin 6 → Bool, (tz 0).testBit (bitIndex x) = target x := by decide +kernel

lemma initialBits (x : Fin 6 → Bool) :
    (rawP.map (· &&& mz 0)).map (fun u => u.testBit (bitIndex x)) = List.ofFn x := by
  simp only [List.map_map, Function.comp_def, Nat.testBit_and, maskBit, Bool.and_true]
  rw [← row_list]
  exact congrArg List.ofFn (funext (rawBit x))

theorem monoOfLive {k : ℕ} {S : Finset ℕ} (raw : (S : Set ℕ) ⊆ WZ [] 0)
    (hl : Live Z0 (mz 0) (tz 0) k 0 S) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = k ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  let init := rawP.map (· &&& mz 0)
  obtain ⟨gs, len, mono, out⟩ := compileLive hl rfl init (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := raw hw
    exact List.mem_map_of_mem (by simpa [rawL] using hz))
  obtain ⟨o, found⟩ := wireIndex out
  have fits : FanInTwo ⟨gs, o⟩ := by
    intro g hg
    obtain ⟨opok, hlen⟩ := mono g hg
    exact ⟨by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at opok ⊢; tauto, hlen⟩
  refine ⟨⟨gs,o⟩, mono, len, ?_⟩
  intro x
  have val := congrArg (fun u : ℕ => u.testBit (bitIndex x)) found
  change ((ex (mz 0) gs init).getD o 0).testBit (bitIndex x) = (tz 0).testBit (bitIndex x) at val
  rw [← getD_map, ex_bit (mz 0) (maskBit x) gs init fits, targetBit] at val
  simpa only [init, initialBits, Circuit.eval, Circuit.wires] using val

end Extraction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = target x := by
  by_cases large : 14 ≤ s
  · exact ⟨isavitaWitness, witness_mono, (show 14 ≤ s from large), witness_eval⟩
  obtain ⟨C, fits, bound, computes⟩ := h
  have hf : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x :=
    fun x => (computes x).trans (f_target x).symm
  obtain ⟨k, hk, t, S, sw, live, lower⟩ := minimumInputLive (Z := 0)
    (by decide +kernel) (by decide +kernel) (bridge C fits hf)
  by_cases hz : t = 0
  · subst t
    obtain ⟨D, mono, size, ev⟩ := Extraction.monoOfLive sw live
    exact ⟨D, mono, by omega, ev⟩
  · exact (rejectPositiveMinimum (by omega) (by omega) sw live lower).elim

end sixin
end PEqualNP.Outside.L_meta_49373
theorem PEqualNP.Outside.L_meta_49373 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676776 * 2 ^ 32 + 3934840960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676776 * 2 ^ 32 + 3934840960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_49373.solve
