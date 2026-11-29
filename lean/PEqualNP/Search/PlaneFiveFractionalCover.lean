import PEqualNP.Outside.L_meta_10002

/-!
# Fractional rectangle covers of the 31 × 31 matrix in L-meta-10009

Ten pairs of masks give 310 rectangles under simultaneous cyclic shifts of the row
and column labels. Each zero occurs in 24 rectangles and each one occurs in none.
The matching lower bound gives every zero a charge of 1/60.
-/

namespace PEqualNP.Search.PlaneFiveFractionalCover

open PEqualNP.Outside.L_meta_10002_aux
open scoped BigOperators

abbrev Vertex := Fin 31
abbrev Cell := Vertex × Vertex
abbrev Box := Finset Vertex × Finset Vertex

def cells (b : Box) : Finset Cell := b.1 ×ˢ b.2

def zeros : Finset Cell := Finset.univ.filter fun p => matrix p.1 p.2 = false

/-- Attainable total weights of finite fractional covers of the zero entries. -/
def coverCosts : Set ℝ :=
  {cost | ∃ (n : ℕ) (box : Fin n → Box) (w : Fin n → ℝ),
    (∀ t, cells (box t) ⊆ zeros) ∧ (∀ t, 0 ≤ w t) ∧
    (∀ p ∈ zeros, 1 ≤ ∑ t, if p ∈ cells (box t) then w t else 0) ∧
    cost = ∑ t, w t}

private def seeds : List (ℕ × ℕ) :=
  [(498785, 939524364), (2769817, 4849699), (9491221, 42074149),
   (9654865, 302137349), (10234025, 270598186), (10299009, 270533643),
   (14961201, 8929318), (20594993, 541196326), (21012687, 50692104),
   (29468803, 50397706)]

private def seed (t : Fin 310) := seeds.getD (t.val / 31) (0, 0)

private def shiftedBit (mask : ℕ) (t : Fin 310) (i : Vertex) : Bool :=
  mask.testBit ((i.val + 31 - t.val % 31) % 31)

private def hit (i j : Vertex) (t : Fin 310) : Bool :=
  shiftedBit (seed t).1 t i && shiftedBit (seed t).2 t j

private def boxAt (t : Fin 310) : Box :=
  (Finset.univ.filter (fun i => shiftedBit (seed t).1 t i = true),
   Finset.univ.filter (fun j => shiftedBit (seed t).2 t j = true))

private theorem mem_box (t : Fin 310) (p : Cell) :
    p ∈ cells (boxAt t) ↔ hit p.1 p.2 t = true := by
  simp [cells, boxAt, hit]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem multiplicity (i j : Vertex) :
    (Finset.univ.filter (fun t => hit i j t = true)).card = (if matrix i j then 0 else 24) := by
  fin_cases i <;> revert j <;> decide +kernel

private theorem upper : (155 / 12 : ℝ) ∈ coverCosts := by
  refine ⟨310, boxAt, fun _ => 1 / 24, ?_, by norm_num, ?_, by norm_num⟩
  · intro t p hp
    have hmem : t ∈ Finset.univ.filter (fun t => hit p.1 p.2 t = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_box t p).mp hp⟩
    have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
    rw [multiplicity] at hpos
    simp only [zeros, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : matrix p.1 p.2 <;> simp_all
  · intro p hp
    have hz : matrix p.1 p.2 = false := (Finset.mem_filter.mp hp).2
    simp_rw [mem_box]
    rw [← Finset.sum_filter]
    norm_num [multiplicity, hz]

private theorem zeroCount : zeros.card = 775 := by decide +kernel

private theorem lower {cost : ℝ} (h : cost ∈ coverCosts) : 155 / 12 ≤ cost := by
  obtain ⟨n, box, w, valid, nonneg, cover, rfl⟩ := h
  have bound (t : Fin n) : ∑ p ∈ zeros, (if p ∈ cells (box t) then w t else 0) ≤ 60 * w t := by
    have filter_eq : zeros.filter (fun p => p ∈ cells (box t)) = cells (box t) := by
      ext p
      exact Finset.mem_filter.trans ⟨And.right, fun hm => ⟨valid t hm, hm⟩⟩
    have area := matrix_area_le_60 (box t).1 (box t).2 (by
      intro i hi j hj
      exact (Finset.mem_filter.mp (valid t (Finset.mem_product.mpr ⟨hi, hj⟩ : (i,j) ∈ cells (box t)))).2)
    rw [← Finset.sum_filter, filter_eq]
    simp only [Finset.sum_const, nsmul_eq_mul, cells, Finset.card_product]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast area) (nonneg t)
  have total : (775 : ℝ) ≤ 60 * ∑ t, w t := calc
    (775 : ℝ) = ∑ _p ∈ zeros, (1 : ℝ) := by simp [zeroCount]
    _ ≤ ∑ p ∈ zeros, ∑ t, (if p ∈ cells (box t) then w t else 0) := Finset.sum_le_sum cover
    _ = ∑ t, ∑ p ∈ zeros, (if p ∈ cells (box t) then w t else 0) := Finset.sum_comm
    _ ≤ ∑ t, 60 * w t := Finset.sum_le_sum fun t _ => bound t
    _ = 60 * ∑ t, w t := by rw [Finset.mul_sum]
  linarith

/-- The fractional cover number with arbitrary nonnegative real weights is exactly 155/12. -/
theorem fractionalCoverNumber : IsLeast coverCosts (155 / 12) :=
  ⟨upper, fun _ => lower⟩

/-! An integer witness for comparison with the 19-rectangle target. -/

def partialMasks : List (ℕ × ℕ) :=
  [(77638308, 92274856), (1351944289, 270614788), (272548100, 1610614821),
   (136381420, 1093533696), (758202368, 537022912), (1074284041, 423630851),
   (1145053264, 147145361), (1285161222, 1190928), (167809041, 444772896),
   (1516707, 805569546), (686754707, 524802), (308413472, 5022084),
   (289411586, 55596612), (8607112, 100663569), (537927120, 586153984),
   (61613128, 2132056), (17072440, 202702946), (1644445830, 1149342720),
   (541276172, 1241538568)]

def partialBoxes : List Box := partialMasks.map fun (r, c) =>
  (Finset.univ.filter fun i => r.testBit i.val = true,
   Finset.univ.filter fun j => c.testBit j.val = true)

private def inPartial (p : Cell) : Bool :=
  partialMasks.any fun (r, c) => r.testBit p.1.val && c.testBit p.2.val

private theorem partial_union (p : Cell) :
    (∃ b ∈ partialBoxes, p ∈ cells b) ↔ inPartial p = true := by
  simp [partialBoxes, cells, inPartial, List.any_eq_true]

set_option maxRecDepth 65536 in
theorem partialCoverage : partialBoxes.length = 19 ∧
    (∀ b ∈ partialBoxes, cells b ⊆ zeros) ∧
    (partialBoxes.toFinset.biUnion cells).card = 761 := by
  have union_eq : partialBoxes.toFinset.biUnion cells =
      Finset.univ.filter (fun p : Cell => inPartial p = true) := by
    ext p
    simpa using partial_union p
  refine ⟨by decide, ?_, by rw [union_eq]; decide +kernel⟩
  have sound : ∀ p : Cell, inPartial p = true → matrix p.1 p.2 = false := by decide +kernel
  intro b hb p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sound p ((partial_union p).mp ⟨b, hb, hp⟩)⟩

end PEqualNP.Search.PlaneFiveFractionalCover
