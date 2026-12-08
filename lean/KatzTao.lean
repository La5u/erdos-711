import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open Finset Real
noncomputable section
namespace KatzTao
set_option linter.unusedSectionVars false

/-! ## Part A : four slopes, pure counting -/

lemma tangent {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 3 - u - v ≤ 1 / (u * v) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hu hv, mul_nonneg hu.le (sq_nonneg (v - 1)), mul_nonneg hv.le (sq_nonneg (u - 1)),
    sq_nonneg (u - v), sq_nonneg (u + v - 2), sq_nonneg (u-1), sq_nonneg (v-1),
    mul_nonneg hu.le (sq_nonneg (u - 1)), mul_nonneg hv.le (sq_nonneg (v - 1)),
    mul_nonneg hu.le (sq_nonneg (u - v)), mul_nonneg hv.le (sq_nonneg (u - v))]

lemma sum_inv_fiber {γ α : Type*} [DecidableEq α] (V : Finset γ) (f : γ → α) :
    ∑ v ∈ V, (1 : ℝ) / #{w ∈ V | f w = f v} = #(V.image f) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := V.image f)
    (fun v hv => mem_image_of_mem f hv)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
  have : ∀ w ∈ V.filter (fun w => f w = f v),
      (1 : ℝ) / #{x ∈ V | f x = f w} = 1 / #{x ∈ V | f x = f v} := by
    intro w hw; rw [(mem_filter.1 hw).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #{x ∈ V | f x = f v} :=
    Nat.cast_pos.2 (card_pos.2 ⟨v, by simp [hv]⟩)
  field_simp
  simp

/-- A1. -/
lemma path_count {γ α β : Type*} [DecidableEq α] [DecidableEq β] (V : Finset γ) (f : γ → α) (g : γ → β) :
    #V ^ 3 ≤ (∑ v ∈ V, #{w ∈ V | f w = f v} * #{w ∈ V | g w = g v})
      * (#(V.image f) * #(V.image g)) := by
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp
  have hn : (0 : ℝ) < #V := by exact_mod_cast card_pos.2 hV
  have hX : (0 : ℝ) < #(V.image f) := by exact_mod_cast card_pos.2 (hV.image f)
  have hY : (0 : ℝ) < #(V.image g) := by exact_mod_cast card_pos.2 (hV.image g)
  set n : ℝ := ((#V : ℕ) : ℝ)
  set X : ℝ := ((#(V.image f) : ℕ) : ℝ)
  set Y : ℝ := ((#(V.image g) : ℕ) : ℝ)
  have key : ∀ v ∈ V, n ^ 2 / (X * Y) * (3 - n / X * (1 / #{w ∈ V | f w = f v})
      - n / Y * (1 / #{w ∈ V | g w = g v}))
      ≤ (#{w ∈ V | f w = f v} : ℝ) * #{w ∈ V | g w = g v} := by
    intro v hv
    have ha : (0 : ℝ) < #{x ∈ V | f x = f v} :=
      Nat.cast_pos.2 (card_pos.2 ⟨v, by simp [hv]⟩)
    have hb : (0 : ℝ) < #{x ∈ V | g x = g v} :=
      Nat.cast_pos.2 (card_pos.2 ⟨v, by simp [hv]⟩)
    have := tangent (u := n / X * (1 / #{w ∈ V | f w = f v}))
      (v := n / Y * (1 / #{w ∈ V | g w = g v})) (by positivity) (by positivity)
    calc _ ≤ n ^ 2 / (X * Y) * _ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by field_simp
  have h := Finset.sum_le_sum key
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_inv_fiber, sum_inv_fiber, Finset.sum_const, nsmul_eq_mul] at h
  have e : n ^ 2 / (X * Y) * (n * 3 - n / X * X - n / Y * Y) = n ^ 3 / (X * Y) := by
    field_simp; ring
  have h' : n ^ 3 / (X * Y) ≤ ∑ v ∈ V, (#{w ∈ V | f w = f v} : ℝ) * #{w ∈ V | g w = g v} := by
    rw [← e]; exact h
  rw [div_le_iff₀ (by positivity)] at h'
  refine (Nat.cast_le (α := ℝ)).1 ?_
  push_cast
  exact h'

/-- A2. -/
theorem four_slope_inj (G : Finset (ℤ × ℤ)) (hG : Set.InjOn (fun g : ℤ × ℤ => g.1 - g.2) G) :
    #G ^ 4 ≤ #(G.image fun g => g.1) ^ 2 * #(G.image fun g => g.1 + g.2) ^ 2
      * #(G.image fun g => g.1 + 2 * g.2) * #(G.image fun g => g.2) ^ 2 := by
  set N0 := #(G.image fun g => g.1)
  set N1 := #(G.image fun g => g.1 + g.2)
  set N2 := #(G.image fun g => g.1 + 2 * g.2)
  set Ni := #(G.image fun g => g.2)
  set V := (G ×ˢ G).filter fun z => z.1.1 = z.2.1 with hVdef
  have h1 : #G ^ 2 ≤ N0 * #V := by
    have e1 : #G = ∑ a ∈ G.image (fun g => g.1), #{g ∈ G | g.1 = a} :=
      card_eq_sum_card_image _ _
    have e2 : #V = ∑ a ∈ G.image (fun g => g.1), #{g ∈ G | g.1 = a} ^ 2 := by
      rw [card_eq_sum_card_fiberwise (f := fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.1)
        (t := G.image (fun g => g.1))]
      · refine sum_congr rfl fun a _ => ?_
        rw [sq, ← card_product]
        congr 1
        ext z
        simp only [hVdef, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩; exact ⟨⟨a1, a4⟩, a2, by rw [← a3, a4]⟩
        · rintro ⟨⟨a1, a4⟩, a2, a5⟩; exact ⟨⟨⟨a1, a2⟩, by rw [a4, a5]⟩, a4⟩
      · intro z hz
        simp only [hVdef, coe_filter, Set.mem_ofPred_eq, mem_product] at hz
        exact mem_coe.2 (mem_image_of_mem _ hz.1.1)
    rw [e2]; conv_lhs => rw [e1]
    exact sq_sum_le_card_mul_sum_sq
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun z => (z.1.1 + z.1.2, z.2.1 + z.2.2)
  let g : (ℤ × ℤ) × (ℤ × ℤ) → ℤ × ℤ := fun z => (z.1.1 + 2 * z.1.2, z.2.2)
  have hf : #(V.image f) ≤ N1 * N1 := by
    rw [← card_product]
    refine card_le_card fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    simp only [hVdef, mem_filter, mem_product] at hz
    exact mem_product.2 ⟨mem_image_of_mem (fun g : ℤ × ℤ => g.1 + g.2) hz.1.1,
      mem_image_of_mem (fun g : ℤ × ℤ => g.1 + g.2) hz.1.2⟩
  have hg : #(V.image g) ≤ N2 * Ni := by
    rw [← card_product]
    refine card_le_card fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
    simp only [hVdef, mem_filter, mem_product] at hz
    exact mem_product.2 ⟨mem_image_of_mem (fun g : ℤ × ℤ => g.1 + 2 * g.2) hz.1.1,
      mem_image.2 ⟨z.2, hz.1.2, rfl⟩⟩
  -- the path set injects into `V × π_∞(G)`
  have hS : ∑ v ∈ V, #{w ∈ V | f w = f v} * #{w ∈ V | g w = g v} ≤ #V * Ni := by
    have : ∑ v ∈ V, #{w ∈ V | f w = f v} * #{w ∈ V | g w = g v}
        = #(V.sigma fun v => {w ∈ V | f w = f v} ×ˢ {w ∈ V | g w = g v}) := by
      rw [card_sigma]; exact sum_congr rfl fun v _ => (card_product _ _).symm
    rw [this, ← card_product]
    refine card_le_card_of_injOn (fun s => (s.2.1, s.2.2.1.2)) ?_ ?_
    · rintro ⟨v, w0, w2⟩ hs
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter] at hs
      have h2 := hs.2.2.1
      simp only [hVdef, mem_filter, mem_product] at h2
      exact mem_coe.2 (mem_product.2 ⟨hs.2.1.1, mem_image_of_mem (fun g : ℤ × ℤ => g.2) h2.1.1⟩)
    · rintro ⟨⟨⟨a, b⟩, a', b'⟩, w0, ⟨⟨c, e⟩, c', e'⟩⟩ hs ⟨⟨⟨i, j⟩, i', j'⟩, w0', ⟨⟨k, l⟩, k', l'⟩⟩ ht heq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product, mem_filter, hVdef, f, g,
        Prod.mk.injEq] at hs ht heq
      obtain ⟨rfl, rfl⟩ := heq
      have hd : ((c', e') : ℤ × ℤ) = (k', l') :=
        hG (mem_coe.2 hs.2.2.1.1.2) (mem_coe.2 ht.2.2.1.1.2) (by simp only; omega)
      simp only [Prod.mk.injEq] at hd
      have : c = k := by omega
      have : a = i := by omega
      have : b = j := by omega
      have : a' = i' := by omega
      have : b' = j' := by omega
      obtain ⟨_, _⟩ := hd
      subst_vars; rfl
  have h2 : #V ^ 2 ≤ (N1 * N1) * (N2 * Ni) * Ni := by
    rcases Nat.eq_zero_or_pos #V with h0 | h0
    · rw [h0]; simp
    have := (path_count V f g).trans (Nat.mul_le_mul hS (Nat.mul_le_mul hf hg))
    refine Nat.le_of_mul_le_mul_left ?_ h0
    calc #V * #V ^ 2 = #V ^ 3 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  calc #G ^ 4 = (#G ^ 2) ^ 2 := by ring
    _ ≤ (N0 * #V) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = N0 ^ 2 * #V ^ 2 := by ring
    _ ≤ N0 ^ 2 * ((N1 * N1) * (N2 * Ni) * Ni) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- A3: final few-slope theorem -/
theorem four_slope (G : Finset (ℤ × ℤ)) (N : ℕ) (h0 : #(G.image fun g => g.1) ≤ N)
    (h1 : #(G.image fun g => g.1 + g.2) ≤ N) (h2 : #(G.image fun g => g.1 + 2 * g.2) ≤ N)
    (hi : #(G.image fun g => g.2) ≤ N) : #(G.image fun g => g.1 - g.2) ^ 4 ≤ N ^ 7 := by
  obtain ⟨G', hG', hinj, him⟩ : ∃ G' ⊆ G, Set.InjOn (fun g : ℤ × ℤ => g.1 - g.2) G' ∧
      G'.image (fun g => g.1 - g.2) = G.image (fun g => g.1 - g.2) := by
    obtain ⟨u, hu, hbij⟩ := Set.SurjOn.exists_bijOn_subset
      (f := fun g : ℤ × ℤ => g.1 - g.2) (s := (G : Set (ℤ × ℤ)))
      (t := ((G.image fun g => g.1 - g.2 : Finset ℤ) : Set ℤ)) (by simp [Set.SurjOn])
    have hfin : u.Finite := G.finite_toSet.subset hu
    refine ⟨hfin.toFinset, by simpa [← coe_subset] using hu, by simpa using hbij.injOn, ?_⟩
    rw [← coe_inj, coe_image, hfin.coe_toFinset, hbij.image_eq]
  rw [← him, card_image_of_injOn hinj]
  have m {f : ℤ × ℤ → ℤ} (h : #(G.image f) ≤ N) : #(G'.image f) ≤ N :=
    (card_le_card (image_subset_image hG')).trans h
  calc _ ≤ _ := four_slope_inj G' hinj
    _ ≤ N ^ 2 * N ^ 2 * N * N ^ 2 := by
      gcongr
      exacts [m h0, m h1, m h2, m hi]
    _ = N ^ 7 := by ring

/-! # Part B : the full theorem -/
open scoped Classical

section Entropy
/-! ## B1 : finite entropy -/
variable {Ω Ω' α β γ : Type*} [Fintype Ω] [Fintype Ω']

structure IsP (p : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- mass of the fibre `X = a` -/
def pm (p : Ω → ℝ) (X : Ω → α) (a : α) : ℝ := ∑ ω, if X ω = a then p ω else 0

def Ent (p : Ω → ℝ) (X : Ω → α) : ℝ := -∑ ω, p ω * log (pm p X (X ω))

/-- `X` determines `Y` on the support of `p` -/
def Det (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ ω ω', p ω ≠ 0 → p ω' ≠ 0 → X ω = X ω' → Y ω = Y ω'

lemma le_pm {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (ω : Ω) : p ω ≤ pm p X (X ω) := by
  have := Finset.single_le_sum (f := fun ω' => if X ω' = X ω then p ω' else 0)
    (fun i _ => by split_ifs <;> simp [hp]) (mem_univ ω)
  simpa [pm] using this

lemma pm_nonneg {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (a : α) : 0 ≤ pm p X a :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hp]

lemma pm_pos {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) {ω : Ω} (h : p ω ≠ 0) :
    0 < pm p X (X ω) := lt_of_lt_of_le (lt_of_le_of_ne (hp ω) h.symm) (le_pm hp X ω)

lemma sum_pm_le {p : Ω → ℝ} (hp : IsP p) (X : Ω → α) (s : Finset α) : ∑ a ∈ s, pm p X a ≤ 1 := by
  unfold pm
  rw [Finset.sum_comm, ← hp.sum_one]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp [hp.nonneg]

/-- B1.1 monotonicity -/
lemma ent_mono {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {X : Ω → α} {Y : Ω → β} (h : Det p X Y) :
    Ent p Y ≤ Ent p X := by
  unfold Ent
  refine neg_le_neg (Finset.sum_le_sum fun ω _ => ?_)
  by_cases h0 : p ω = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left (log_le_log (pm_pos hp X h0) ?_) (hp ω)
  refine Finset.sum_le_sum fun ω' _ => ?_
  by_cases h1 : p ω' = 0
  · simp [h1]
  by_cases h2 : X ω' = X ω
  · simp [h2, h ω' ω h1 h0 h2]
  · simp only [h2, ite_false]; split_ifs <;> simp [hp]

/-- B1.2 transport along a measure-preserving map -/
lemma push_sum {r : Ω' → ℝ} {q : Ω → ℝ} (f : Ω' → Ω)
    (h : ∀ y, ∑ x, (if f x = y then r x else 0) = q y) (F : Ω → ℝ) :
    ∑ x, r x * F (f x) = ∑ y, q y * F y := by
  simp_rw [← h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ite_mul]

lemma pm_transport {r : Ω' → ℝ} {q : Ω → ℝ} (f : Ω' → Ω)
    (h : ∀ y, ∑ x, (if f x = y then r x else 0) = q y) (Y : Ω → α) (a : α) :
    pm r (fun x => Y (f x)) a = pm q Y a := by
  have := push_sum f h fun y => if Y y = a then 1 else 0
  simpa [pm] using this

lemma ent_transport {r : Ω' → ℝ} {q : Ω → ℝ} (f : Ω' → Ω)
    (h : ∀ y, ∑ x, (if f x = y then r x else 0) = q y) (Y : Ω → α) :
    Ent r (fun x => Y (f x)) = Ent q Y := by
  unfold Ent
  simp_rw [pm_transport f h]
  rw [push_sum f h fun y => log (pm q Y (Y y))]

/-- B1.3 Gibbs -/
lemma gibbs {p : Ω → ℝ} (hp : IsP p) (X : Ω → α) (g : α → ℝ) (hg : ∀ a, 0 ≤ g a)
    (hs : ∑ a ∈ univ.image X, g a ≤ 1) (hpos : ∀ ω, p ω ≠ 0 → 0 < g (X ω)) :
    Ent p X ≤ -∑ ω, p ω * log (g (X ω)) := by
  have h1 : ∀ ω, p ω * log (g (X ω)) - p ω * log (pm p X (X ω))
      ≤ p ω * (g (X ω) / pm p X (X ω)) - p ω := by
    intro ω
    by_cases h0 : p ω = 0
    · simp [h0]
    have a := hpos ω h0
    have b := pm_pos hp.nonneg X h0
    have := log_le_sub_one_of_pos (div_pos a b)
    rw [log_div a.ne' b.ne'] at this
    nlinarith [hp.nonneg ω, mul_le_mul_of_nonneg_left this (hp.nonneg ω)]
  have h2 : ∑ ω, p ω * (g (X ω) / pm p X (X ω)) ≤ 1 := by
    refine le_trans ?_ hs
    rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := univ.image X)
      (fun v hv => mem_image_of_mem X hv)]
    refine Finset.sum_le_sum fun a _ => ?_
    have : ∑ ω ∈ univ.filter (fun ω => X ω = a), p ω * (g (X ω) / pm p X (X ω))
        = pm p X a * (g a / pm p X a) := by
      rw [pm, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs with h
      · subst h; rfl
      · simp
    rw [this]
    rcases eq_or_ne (pm p X a) 0 with h0 | h0
    · simp [h0, hg]
    · rw [mul_div_cancel₀ _ h0]
  have h3 := Finset.sum_le_sum fun ω (_ : ω ∈ univ) => h1 ω
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp.sum_one] at h3
  unfold Ent
  linarith

/-! ## B2 : gluing two spaces along a common variable -/
def couple (p : Ω → ℝ) (q : Ω' → ℝ) (A : Ω → α) (B : Ω' → α) : Ω × Ω' → ℝ :=
  fun z => if A z.1 = B z.2 then p z.1 * q z.2 / pm p A (A z.1) else 0

section couple
variable {p : Ω → ℝ} {q : Ω' → ℝ} {A : Ω → α} {B : Ω' → α}

lemma couple_supp (z : Ω × Ω') (h : couple p q A B z ≠ 0) :
    p z.1 ≠ 0 ∧ q z.2 ≠ 0 ∧ A z.1 = B z.2 := by
  unfold couple at h
  split_ifs at h with h1
  · refine ⟨fun h0 => h (by simp [h0]), fun h0 => h (by simp [h0]), h1⟩
  · exact absurd rfl h

lemma couple_nonneg (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω) (z) : 0 ≤ couple p q A B z := by
  unfold couple
  split_ifs
  · exact div_nonneg (mul_nonneg (hp _) (hq _)) (pm_nonneg hp _ _)
  · rfl

lemma couple_fst (hp : ∀ ω, 0 ≤ p ω) (hAB : ∀ a, pm p A a = pm q B a) (x : Ω) :
    ∑ y, couple p q A B (x, y) = p x := by
  have : ∑ y, couple p q A B (x, y) = p x / pm p A (A x) * pm q B (A x) := by
    rw [show pm q B (A x) = ∑ y, if B y = A x then q y else 0 from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [couple, eq_comm (a := A x)]
    split_ifs <;> ring
  rw [this, ← hAB]
  by_cases h0 : p x = 0
  · simp [h0]
  · exact div_mul_cancel₀ _ (pm_pos hp A h0).ne'

lemma couple_snd (hq : ∀ ω, 0 ≤ q ω) (hAB : ∀ a, pm p A a = pm q B a) (y : Ω') :
    ∑ x, couple p q A B (x, y) = q y := by
  have : ∑ x, couple p q A B (x, y) = q y / pm q B (B y) * pm p A (B y) := by
    rw [show pm p A (B y) = ∑ x, if A x = B y then p x else 0 from rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [couple]
    split_ifs with h
    · rw [h, hAB]; ring
    · simp
  rw [this, hAB]
  by_cases h0 : q y = 0
  · simp [h0]
  · exact div_mul_cancel₀ _ (pm_pos hq B h0).ne'

lemma couple_isP (hp : IsP p) (hq : IsP q) (hAB : ∀ a, pm p A a = pm q B a) :
    IsP (couple p q A B) :=
  ⟨couple_nonneg hp.nonneg hq.nonneg, by
    rw [Fintype.sum_prod_type]; simp_rw [couple_fst hp.nonneg hAB]; exact hp.sum_one⟩

lemma push_fst (hp : ∀ ω, 0 ≤ p ω) (hAB : ∀ a, pm p A a = pm q B a) (y : Ω) :
    ∑ z, (if z.1 = y then couple p q A B z else 0) = p y := by
  rw [Fintype.sum_prod_type_right, ← couple_fst hp hAB y]
  simp

lemma push_snd (hq : ∀ ω, 0 ≤ q ω) (hAB : ∀ a, pm p A a = pm q B a) (y : Ω') :
    ∑ z, (if z.2 = y then couple p q A B z else 0) = q y := by
  rw [Fintype.sum_prod_type, ← couple_snd hq hAB y]
  simp

lemma pm_couple {X : Ω → β} {Y : Ω' → γ}
    (hA : Det p X A) (hB : Det q Y B) {x : Ω} {y : Ω'} (hx : p x ≠ 0) (hy : q y ≠ 0)
    (hxy : A x = B y) :
    pm (couple p q A B) (fun z => (X z.1, Y z.2)) (X x, Y y)
      = pm p X (X x) * pm q Y (Y y) / pm p A (A x) := by
  unfold pm
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : p a = 0
  · simp [couple, ha]
  by_cases hb : q b = 0
  · simp [couple, hb]
  by_cases h1 : X a = X x
  · by_cases h2 : Y b = Y y
    · have e1 := hA a x ha hx h1
      have e2 := hB b y hb hy h2
      simp [couple, h1, h2, e1, e2, hxy, pm]
    · simp [h2]
  · simp [h1]

/-- B2.3 -/
lemma ent_couple (hp : IsP p) (hq : IsP q) (hAB : ∀ a, pm p A a = pm q B a)
    {X : Ω → β} {Y : Ω' → γ} (hA : Det p X A) (hB : Det q Y B) :
    Ent (couple p q A B) (fun z => (X z.1, Y z.2)) = Ent p X + Ent q Y - Ent p A := by
  have e1 : ∀ F : Ω → ℝ, ∑ z, couple p q A B z * F z.1 = ∑ x, p x * F x := by
    intro F
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, couple_fst hp.nonneg hAB]
  have e2 : ∀ F : Ω' → ℝ, ∑ z, couple p q A B z * F z.2 = ∑ x, q x * F x := by
    intro F
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul, couple_snd hq.nonneg hAB]
  have key : ∀ z, couple p q A B z
        * log (pm (couple p q A B) (fun z => (X z.1, Y z.2)) (X z.1, Y z.2))
      = couple p q A B z * log (pm p X (X z.1)) + couple p q A B z * log (pm q Y (Y z.2))
        - couple p q A B z * log (pm p A (A z.1)) := by
    intro z
    by_cases h0 : couple p q A B z = 0
    · simp [h0]
    obtain ⟨hx, hy, hxy⟩ := couple_supp z h0
    have a := (pm_pos hp.nonneg X hx).ne'
    have b := (pm_pos hq.nonneg Y hy).ne'
    have c := (pm_pos hp.nonneg A hx).ne'
    rw [pm_couple hA hB hx hy hxy, log_div (mul_ne_zero a b) c, log_mul a b]
    ring
  unfold Ent
  rw [Finset.sum_congr rfl fun z _ => key z, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    e1 (fun x => log (pm p X (X x))), e2 (fun y => log (pm q Y (Y y))),
    e1 (fun x => log (pm p A (A x)))]
  ring

end couple

/-- B2.4 submodularity, in the only form ever used -/
lemma submod {δ : Type*} {p : Ω → ℝ} (hp : IsP p) {L : Ω → α} {R : Ω → β} {Z : Ω → γ} {F : Ω → δ}
    (hL : Det p L Z) (hR : Det p R Z) (hF : Det p (fun ω => (L ω, R ω)) F) :
    Ent p F + Ent p Z ≤ Ent p L + Ent p R := by
  have hc : IsP (couple p p Z Z) := couple_isP hp hp fun _ => rfl
  have val : ∀ ω, p ω ≠ 0 → pm (couple p p Z Z) (fun z => (L z.1, R z.2)) (L ω, R ω)
      = pm p L (L ω) * pm p R (R ω) / pm p Z (Z ω) := fun ω h => pm_couple hL hR h h rfl
  have g := gibbs hp (fun ω => (L ω, R ω)) (pm (couple p p Z Z) (fun z => (L z.1, R z.2)))
    (pm_nonneg hc.nonneg _) (sum_pm_le hc _ _) (by
      intro ω h
      rw [val ω h]
      exact div_pos (mul_pos (pm_pos hp.nonneg L h) (pm_pos hp.nonneg R h)) (pm_pos hp.nonneg Z h))
  have e : ∀ ω, p ω * log (pm (couple p p Z Z) (fun z => (L z.1, R z.2)) (L ω, R ω))
      = p ω * log (pm p L (L ω)) + p ω * log (pm p R (R ω)) - p ω * log (pm p Z (Z ω)) := by
    intro ω
    by_cases h : p ω = 0
    · simp [h]
    have a := (pm_pos hp.nonneg L h).ne'
    have b := (pm_pos hp.nonneg R h).ne'
    have c := (pm_pos hp.nonneg Z h).ne'
    rw [val ω h, log_div (mul_ne_zero a b) c, log_mul a b]
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib, Finset.sum_add_distrib] at g
  have m := ent_mono hp.nonneg hF
  unfold Ent at *
  linarith

/-- B1.4 -/
lemma ent_le_log_card {p : Ω → ℝ} (hp : IsP p) (X : Ω → α) (s : Finset α) (hs : ∀ ω, X ω ∈ s) :
    Ent p X ≤ log #s := by
  have hne : Nonempty Ω := by
    by_contra h
    have := hp.sum_one
    rw [not_nonempty_iff] at h
    simp at this
  have hc : (0 : ℝ) < #s := Nat.cast_pos.2 (card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have g := gibbs hp X (fun _ => (#s : ℝ)⁻¹) (fun _ => by positivity)
    (by
      rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hc]
      exact Nat.cast_le.2 (card_le_card fun a ha => by
        obtain ⟨ω, _, rfl⟩ := mem_image.1 ha; exact hs ω))
    (fun _ _ => by positivity)
  rw [← Finset.sum_mul, hp.sum_one, log_inv] at g
  linarith

/-- B1.5 -/
lemma ent_uniform [Nonempty Ω] (X : Ω → α) (hX : Function.Injective X) :
    Ent (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) X = log (Fintype.card Ω) := by
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  simp [Ent, pm, hX.eq_iff, log_inv, hc.ne']
end Entropy

section Corners
/-! ## B3 : data attached to `(p, W, d, φ)` -/
/-- the projection of the line labelled `d` at height `t` -/
def P (φ : ℚ → ℚ) (t d : ℚ) : ℚ := φ d + t * d

variable {Ω κ : Type} [Fintype Ω]

def hh (p : Ω → ℝ) (W : Ω → κ) (d : Ω → ℚ) : ℝ := Ent p (fun ω => (d ω, W ω)) - Ent p W
def AA (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ) (s : ℚ) : Ω → ℚ × κ := fun ω => (P φ s (d ω), W ω)
def xx (p : Ω → ℝ) (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ) (t : ℚ) : ℝ :=
  Ent p (AA W d φ t) - Ent p W
def VV (p : Ω → ℝ) (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ) (s : ℚ) : Ω × Ω → ℝ :=
  couple p p (AA W d φ s) (AA W d φ s)
def QQ (p : Ω → ℝ) (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ) (s u v : ℚ) : ℝ :=
  Ent (VV p W d φ s) (fun z => ((P φ u (d z.1), P φ v (d z.2)), W z.1)) - Ent p W

def SD (T : Finset ℚ) (β : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), IsP p → ∀ (κ : Type) (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ),
    ∃ t ∈ T, hh p W d ≤ β * xx p W d φ t

variable {p : Ω → ℝ} (hp : IsP p) (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ)
include hp

lemma xx_nonneg (t : ℚ) : 0 ≤ xx p W d φ t :=
  sub_nonneg.2 (ent_mono hp.nonneg fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

lemma VV_isP (s : ℚ) : IsP (VV p W d φ s) := couple_isP hp hp fun _ => rfl

lemma VV_fst {α : Type*} (s : ℚ) (Y : Ω → α) : Ent (VV p W d φ s) (fun z => Y z.1) = Ent p Y :=
  ent_transport Prod.fst (push_fst hp.nonneg fun _ => rfl) Y

lemma VV_snd {α : Type*} (s : ℚ) (Y : Ω → α) : Ent (VV p W d φ s) (fun z => Y z.2) = Ent p Y :=
  ent_transport Prod.snd (push_snd hp.nonneg fun _ => rfl) Y

omit hp in
lemma VV_supp {s : ℚ} {z : Ω × Ω} (h : VV p W d φ s z ≠ 0) :
    P φ s (d z.1) = P φ s (d z.2) ∧ W z.1 = W z.2 := Prod.ext_iff.1 (couple_supp z h).2.2

lemma QQ_nonneg (s u v : ℚ) : 0 ≤ QQ p W d φ s u v := by
  have := ent_mono (VV_isP hp W d φ s).nonneg (X := fun z => ((P φ u (d z.1), P φ v (d z.2)), W z.1))
    (Y := fun z => W z.1) fun _ _ _ _ h => (Prod.ext_iff.1 h).2
  rw [VV_fst hp W d φ s W] at this
  exact sub_nonneg.2 this

lemma QQ_le (s u v : ℚ) : QQ p W d φ s u v ≤ xx p W d φ u + xx p W d φ v := by
  have := submod (VV_isP hp W d φ s) (L := fun z => AA W d φ u z.1) (R := fun z => AA W d φ v z.2)
    (Z := fun z => W z.1) (F := fun z => ((P φ u (d z.1), P φ v (d z.2)), W z.1))
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
    (fun z z' hz hz' h => by
      exact (VV_supp W d φ hz).2.trans ((Prod.ext_iff.1 h).2.trans (VV_supp W d φ hz').2.symm))
    (fun z z' _ _ h => by
      simp only [AA, Prod.mk.injEq] at h ⊢
      exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
  rw [VV_fst hp W d φ s W, VV_fst hp W d φ s (AA W d φ u), VV_snd hp W d φ s (AA W d φ v)] at this
  unfold QQ xx
  linarith
omit hp

/-! ## B4 : rational identities -/
/-- the dual slope -/
def dual (s u v r t : ℚ) : ℚ := v + (r - s) * (t - v) / ((r - u) * (t - s))

lemma dual_ne {s u v r t : ℚ} (h1 : r ≠ s) (h2 : r ≠ u) (h3 : t ≠ s) (h4 : t ≠ v) :
    v ≠ dual s u v r t := by
  have : (r - s) * (t - v) / ((r - u) * (t - s)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h4))
      (mul_ne_zero (sub_ne_zero.2 h2) (sub_ne_zero.2 h3))
  intro h
  exact this (by unfold dual at h; linarith)

lemma mu_eq {s u r a1 a2 d1 d2 d3 : ℚ} (h1 : r ≠ s) (h : a1 + s * d1 = a2 + s * d2) :
    a1 + u * d1 + d3 = (u - s) / (r - s) * (a1 + r * d1)
      + ((r - u) / (r - s) * (a2 + s * d2) + d3) := by
  have := sub_ne_zero.2 h1
  rw [← h]; field_simp; ring

lemma nu_eq {s u v r t a2 a3 d2 d3 : ℚ} (h1 : r ≠ s) (h2 : r ≠ u) (h3 : t ≠ s) (h4 : t ≠ v)
    (h : a2 + v * d2 = a3 + v * d3) :
    (r - u) / (r - s) * (a2 + s * d2) + d3
      = (r - u) / (r - s) * ((s - v) / (t - v)) * (a2 + t * d2)
        + (r - u) / (r - s) * ((t - s) / (t - v)) * (a3 + dual s u v r t * d3) := by
  have := sub_ne_zero.2 h1; have := sub_ne_zero.2 h2
  have := sub_ne_zero.2 h3; have := sub_ne_zero.2 h4
  have e : a3 = a2 + v * d2 - v * d3 := by linarith
  rw [e]; unfold dual; field_simp; ring

/-! ## B5 : the corner inequality -/
theorem core {T4 T5 : Finset ℚ} {β : ℝ} (hβ : 1 ≤ β) {s u v : ℚ} (hsv : s ≠ v)
    (h4 : SD T4 β) (a4 : ∀ r ∈ T4, r ≠ s ∧ r ≠ u) (h5 : SD T5 β) (a5 : ∀ t ∈ T5, t ≠ s ∧ t ≠ v)
    (hp : IsP p) :
    ∃ r ∈ T4, ∃ t ∈ T5,
      (β ^ 2 + 3 * β - 2) * hh p W d + (β - 1) ^ 2 * QQ p W d φ s u v
        ≤ β ^ 2 * QQ p W d φ v t (dual s u v r t)
          + (β - 1) ^ 2 * (xx p W d φ u + xx p W d φ v) + (β - 1) * β * xx p W d φ r
          + β * xx p W d φ v + (β - 1) * (xx p W d φ s + xx p W d φ v) := by
  set V := VV p W d φ v with hV
  have PV : IsP V := VV_isP hp W d φ v
  have hAB : ∀ a, pm p (AA W d φ s) a = pm V (fun y => AA W d φ s y.1) a := by
    intro a
    have e := push_fst (p := p) (q := p) (A := AA W d φ v) (B := AA W d φ v) hp.nonneg fun _ => rfl
    exact (pm_transport Prod.fst e (AA W d φ s) a).symm
  set C : Ω × (Ω × Ω) → ℝ := couple p V (AA W d φ s) (fun y => AA W d φ s y.1) with hC
  have PC : IsP C := couple_isP hp PV hAB
  -- support
  have supp : ∀ z, C z ≠ 0 → (φ (d z.1) + s * d z.1 = φ (d z.2.1) + s * d z.2.1) ∧
      (φ (d z.2.1) + v * d z.2.1 = φ (d z.2.2) + v * d z.2.2) ∧
      W z.2.1 = W z.1 ∧ W z.2.2 = W z.1 := by
    intro z hz
    obtain ⟨_, h2, h3⟩ := couple_supp z hz
    have h4 := VV_supp W d φ h2
    have h3 := Prod.ext_iff.1 h3
    exact ⟨h3.1, h4.1, h3.2.symm, h4.2.symm.trans h3.2.symm⟩
  -- marginals
  have m1 : ∀ {α : Type} (Y : Ω → α), Ent C (fun z => Y z.1) = Ent p Y := fun Y =>
    ent_transport Prod.fst (push_fst hp.nonneg hAB) Y
  have m2 : ∀ {α : Type} (Y : Ω × Ω → α), Ent C (fun z => Y z.2) = Ent V Y := fun Y =>
    ent_transport Prod.snd (push_snd PV.nonneg hAB) Y
  have m3 : ∀ {α : Type} (Y : Ω → α), Ent C (fun z => Y z.2.1) = Ent p Y := fun Y =>
    (m2 fun y => Y y.1).trans (VV_fst hp W d φ v Y)
  have m12 : ∀ {α : Type} (Y : Ω × Ω → α),
      Ent C (fun z => Y (z.1, z.2.1)) = Ent (VV p W d φ s) Y := fun Y => by
    refine ent_transport (fun z : Ω × (Ω × Ω) => (z.1, z.2.1)) ?_ Y
    rintro ⟨x, y⟩
    have e := couple_fst (p := p) (q := p) (A := AA W d φ v) (B := AA W d φ v) hp.nonneg
      (fun _ => rfl) y
    have : ∑ c, C (x, (y, c)) = VV p W d φ s (x, y) := by
      simp only [hC, VV, couple]
      split_ifs with h
      · rw [← Finset.sum_div, ← Finset.mul_sum]
        congr 2
      · simp
    rw [← this, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (by intro b _ hb; simp [hb]) (by simp)]
    rw [Finset.sum_eq_single y (by intro b _ hb; simp [hb]) (by simp)]
    simp
  -- entropies of the full objects
  let D : Ω → ℚ × κ := fun ω => (d ω, W ω)
  have dD : ∀ t, Det p D (AA W d φ t) := fun t ω ω' _ _ h => by
    simp only [D, AA, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1], h.2⟩
  have eV : Ent V (fun y => (D y.1, D y.2)) = Ent p D + Ent p D - Ent p (AA W d φ v) :=
    ent_couple hp hp (fun _ => rfl) (dD v) (dD v)
  have eC : Ent C (fun z => (D z.1, (D z.2.1, D z.2.2)))
      = Ent p D + Ent V (fun y => (D y.1, D y.2)) - Ent p (AA W d φ s) :=
    ent_couple hp PV hAB (dD s) (Y := fun y => (D y.1, D y.2)) fun y y' _ _ h => by
      simp only [D, AA, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1.1], h.1.2⟩
  let μ : Ω × (Ω × Ω) → ℚ := fun z => φ (d z.1) + u * d z.1 + d z.2.2
  -- (ii)
  have L1 : Ent C (fun z => (d z.1, d z.2.1, W z.1)) + Ent p (AA W d φ s) ≤ Ent p D + Ent p D := by
    have := submod PC (L := fun z => D z.1) (R := fun z => D z.2.1) (Z := fun z => AA W d φ s z.1)
      (F := fun z => (d z.1, d z.2.1, W z.1))
      (fun z z' _ _ h => by
        simp only [D, AA, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1], h.2⟩)
      (fun z z' hz hz' h => by
        have a := supp z hz; have b := supp z' hz'
        simp only [D, AA, P, Prod.mk.injEq] at h ⊢
        exact ⟨by rw [a.1, b.1, h.1], by rw [← a.2.2.1, ← b.2.2.1, h.2]⟩)
      (fun z z' _ _ h => by
        simp only [D, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2.1, h.1.2⟩)
    rwa [m1 (AA W d φ s), m1 D, m3 D] at this
  have L2 : Ent C (fun z => (P φ u (d z.1), μ z, W z.1)) + Ent p W
      ≤ Ent p (AA W d φ u) + Ent C (fun z => (μ z, W z.1)) := by
    have := submod PC (L := fun z => AA W d φ u z.1) (R := fun z => (μ z, W z.1))
      (Z := fun z => W z.1) (F := fun z => (P φ u (d z.1), μ z, W z.1))
      (fun _ _ _ _ h => (Prod.ext_iff.1 h).2) (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
      (fun z z' _ _ h => by
        simp only [AA, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2.1, h.1.2⟩)
    rwa [m1 (AA W d φ u), m1 W] at this
  have L3 : Ent C (fun z => (D z.1, (D z.2.1, D z.2.2)))
      + Ent (VV p W d φ s) (fun z => ((P φ u (d z.1), P φ v (d z.2)), W z.1))
      ≤ Ent C (fun z => (d z.1, d z.2.1, W z.1)) + Ent C (fun z => (P φ u (d z.1), μ z, W z.1)) := by
    have d3 : ∀ z z' : Ω × (Ω × Ω), P φ u (d z.1) = P φ u (d z'.1) → μ z = μ z' →
        d z.2.2 = d z'.2.2 := by
      intro z z' h1 h2; simp only [μ, P] at h1 h2; linarith
    have := submod PC (L := fun z => (d z.1, d z.2.1, W z.1))
      (R := fun z => (P φ u (d z.1), μ z, W z.1))
      (Z := fun z => ((P φ u (d z.1), P φ v (d z.2.1)), W z.1))
      (F := fun z => (D z.1, (D z.2.1, D z.2.2)))
      (fun z z' _ _ h => by
        simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨by rw [h.1], by rw [h.2.1]⟩, h.2.2⟩)
      (fun z z' hz hz' h => by
        have a := supp z hz; have b := supp z' hz'
        simp only [Prod.mk.injEq] at h ⊢
        refine ⟨⟨h.1, ?_⟩, h.2.2⟩
        have := d3 z z' h.1 h.2.1
        simp only [P]
        rw [a.2.1, b.2.1, this])
      (fun z z' hz hz' h => by
        have a := supp z hz; have b := supp z' hz'
        simp only [D, Prod.mk.injEq] at h ⊢
        have := d3 z z' h.2.1 h.2.2.1
        refine ⟨⟨h.1.1, h.1.2.2⟩, ⟨h.1.2.1, ?_⟩, this, ?_⟩
        · rw [a.2.2.1, b.2.2.1, h.1.2.2]
        · rw [a.2.2.2, b.2.2.2, h.1.2.2])
    rwa [m12 fun y => ((P φ u (d y.1), P φ v (d y.2)), W y.1)] at this
  -- (iii)
  obtain ⟨r, hr, i3⟩ := h4 _ C PC _ (fun z => (μ z, W z.1)) (fun z => d z.1) φ
  obtain ⟨r1, r2⟩ := a4 r hr
  let ν : Ω × Ω → ℚ := fun y => (r - u) / (r - s) * (φ (d y.1) + s * d y.1) + d y.2
  have K1 : Ent C (fun z => (D z.1, (D z.2.1, D z.2.2)))
      ≤ Ent C (fun z => (d z.1, (μ z, W z.1))) := by
    refine ent_mono PC.nonneg fun z z' hz hz' h => ?_
    have a := supp z hz; have b := supp z' hz'
    simp only [D, Prod.mk.injEq] at h ⊢
    have e3 : d z.2.2 = d z'.2.2 := by
      have := h.2.1; simp only [μ] at this; rw [h.1] at this; linarith
    have e2 : d z.2.1 = d z'.2.1 := by
      have a1 := a.1; have a2 := a.2.1; have b1 := b.1; have b2 := b.2.1
      rw [h.1] at a1; rw [e3] at a2
      refine mul_left_cancel₀ (sub_ne_zero.2 hsv) ?_
      linarith
    refine ⟨⟨h.1, h.2.2⟩, ⟨e2, ?_⟩, e3, ?_⟩
    · rw [a.2.2.1, b.2.2.1, h.2.2]
    · rw [a.2.2.2, b.2.2.2, h.2.2]
  have K2 : Ent C (AA (fun z => (μ z, W z.1)) (fun z => d z.1) φ r) + Ent p W
      ≤ Ent p (AA W d φ r) + Ent V (fun y => (ν y, W y.1)) := by
    have := submod PC (L := fun z => AA W d φ r z.1) (R := fun z => (ν z.2, W z.2.1))
      (Z := fun z => W z.1) (F := AA (fun z => (μ z, W z.1)) (fun z => d z.1) φ r)
      (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
      (fun z z' hz hz' h => by
        exact (supp z hz).2.2.1.symm.trans ((Prod.ext_iff.1 h).2.trans (supp z' hz').2.2.1))
      (fun z z' hz hz' h => by
        simp only [AA, P, Prod.mk.injEq] at h ⊢
        refine ⟨h.1.1, ?_, h.1.2⟩
        simp only [μ]
        rw [mu_eq r1 (supp z hz).1, mu_eq r1 (supp z' hz').1, h.1.1]
        have := h.2.1; simp only [ν] at this; rw [this])
    rwa [m1 (AA W d φ r), m1 W, m2 fun y => (ν y, W y.1)] at this
  -- (iv)
  obtain ⟨t, ht, i4⟩ := h5 _ V PV _ (fun y => (ν y, W y.1)) (fun y => d y.1) φ
  obtain ⟨t1, t2⟩ := a5 t ht
  have J1 : Ent V (fun y => (D y.1, D y.2)) ≤ Ent V (fun y => (d y.1, (ν y, W y.1))) := by
    refine ent_mono PV.nonneg fun y y' hy hy' h => ?_
    have a := VV_supp W d φ hy; have b := VV_supp W d φ hy'
    simp only [D, Prod.mk.injEq] at h ⊢
    refine ⟨⟨h.1, h.2.2⟩, ?_, by rw [← a.2, ← b.2, h.2.2]⟩
    have := h.2.1; simp only [ν] at this; rw [h.1] at this; linarith
  have J2 : Ent V (AA (fun y => (ν y, W y.1)) (fun y => d y.1) φ t)
      ≤ Ent V (fun y => ((P φ t (d y.1), P φ (dual s u v r t) (d y.2)), W y.1)) := by
    refine ent_mono PV.nonneg fun y y' hy hy' h => ?_
    have a := VV_supp W d φ hy; have b := VV_supp W d φ hy'
    simp only [AA, P, Prod.mk.injEq] at h a b ⊢
    refine ⟨h.1.1, ?_, h.2⟩
    simp only [ν]
    rw [nu_eq r1 r2 t1 t2 a.1, nu_eq r1 r2 t1 t2 b.1, h.1.1, h.1.2]
  refine ⟨r, hr, t, ht, ?_⟩
  -- arithmetic
  unfold hh xx at i3 i4
  set n := Ent V (fun y => (ν y, W y.1))
  set m := Ent C (fun z => (μ z, W z.1))
  have hD : hh p W d = Ent p D - Ent p W := rfl
  have I2 : (3 * hh p W d - xx p W d φ s - xx p W d φ v) + QQ p W d φ s u v
      ≤ 2 * hh p W d - xx p W d φ s + (m - Ent p W) + xx p W d φ u := by
    rw [hD]; unfold xx QQ; linarith
  have I3 : (3 * hh p W d - xx p W d φ s - xx p W d φ v) - (m - Ent p W)
      ≤ β * (xx p W d φ r + (n - Ent p W) - (m - Ent p W)) := by
    refine le_trans ?_ (i3.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    · rw [hD]; unfold xx; linarith
    · unfold xx; linarith
  have I4 : 2 * hh p W d - xx p W d φ v - (n - Ent p W)
      ≤ β * (QQ p W d φ v t (dual s u v r t) - (n - Ent p W)) := by
    refine le_trans ?_ (i4.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)))
    · rw [hD]; unfold xx; linarith
    · unfold QQ; linarith
  have J2' := mul_le_mul_of_nonneg_left I2 (sq_nonneg (β - 1))
  have J3' := mul_le_mul_of_nonneg_left I3 (sub_nonneg.2 hβ)
  have J4' := mul_le_mul_of_nonneg_left I4 (by linarith : (0 : ℝ) ≤ β)
  linarith [J2', J3', J4']
end Corners

/-! ## B6 : moving slopes, base case -/
lemma SD.translate {T : Finset ℚ} {β : ℝ} (h : SD T β) (b : ℚ) : SD (T.image (· + b)) β := by
  intro Ω _ p hp κ W d φ
  obtain ⟨t, ht, i⟩ := h Ω p hp κ W d (fun x => φ x + b * x)
  refine ⟨t + b, mem_image_of_mem _ ht, i.trans_eq ?_⟩
  have : AA W d (fun x => φ x + b * x) t = AA W d φ (t + b) := by
    funext ω; simp only [AA, P]; congr 1; ring
  unfold xx; rw [this]

lemma SD.avoid {T : Finset ℚ} {β : ℝ} (h : SD T β) (x y : ℚ) :
    ∃ T' : Finset ℚ, SD T' β ∧ ∀ t ∈ T', t ≠ x ∧ t ≠ y := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (T.image (fun t => x - t) ∪ T.image (fun t => y - t))
  refine ⟨_, h.translate b, fun t ht => ?_⟩
  obtain ⟨t, ht0, rfl⟩ := mem_image.1 ht
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at hb
  exact ⟨fun e => hb.1 t ht0 (by linarith), fun e => hb.2 t ht0 (by linarith)⟩

lemma SD.mono {T : Finset ℚ} {β β' : ℝ} (h : SD T β) (hb : β ≤ β') : SD T β' := by
  intro Ω _ p hp κ W d φ
  obtain ⟨t, ht, i⟩ := h Ω p hp κ W d φ
  exact ⟨t, ht, i.trans (mul_le_mul_of_nonneg_right hb (xx_nonneg hp W d φ t))⟩

lemma SD.base : SD {0, 1} 2 := by
  intro Ω _ p hp κ W d φ
  have : hh p W d ≤ xx p W d φ 0 + xx p W d φ 1 := by
    have := submod hp (L := AA W d φ 0) (R := AA W d φ 1) (Z := W) (F := fun ω => (d ω, W ω))
      (fun _ _ _ _ h => (Prod.ext_iff.1 h).2) (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)
      (fun z z' _ _ h => by
        simp only [AA, P, Prod.mk.injEq] at h ⊢
        exact ⟨by linarith [h.1.1, h.2.1], h.1.2⟩)
    unfold hh xx; linarith
  rcases le_total (xx p W d φ 0) (xx p W d φ 1) with h | h
  · exact ⟨1, by simp, by linarith⟩
  · exact ⟨0, by simp, by linarith⟩

/-! ## B7 : telescoping -/
theorem tree {T0 : Finset ℚ} {β : ℝ} (hSD : SD T0 β) (h1 : 1 ≤ β) (h2 : β ≤ 2) (M : ℕ) :
    ∀ s u v : ℚ, s ≠ v → ∃ T : Finset ℚ, ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), IsP p →
      ∀ (κ : Type) (W : Ω → κ) (d : Ω → ℚ) (φ : ℚ → ℚ) (N ε : ℝ), 0 < ε →
      (∀ t ∈ T, xx p W d φ t ≤ N) →
      (3 * β ^ 2 + 2 * β - 2) * N + ε ≤ (β ^ 2 + 3 * β - 2) * hh p W d →
      M * ε ≤ 2 * N - QQ p W d φ s u v := by
  induction M with
  | zero =>
    intro s u v _
    refine ⟨{u, v}, fun Ω _ p hp κ W d φ N ε _ hN _ => ?_⟩
    have := QQ_le hp W d φ s u v
    have := hN u (by simp)
    have := hN v (by simp)
    push_cast; linarith
  | succ M ih =>
    intro s u v hsv
    obtain ⟨T4, h4, a4⟩ := hSD.avoid s u
    obtain ⟨T5, h5, a5⟩ := hSD.avoid s v
    choose! S hS using ih
    refine ⟨{s, u, v} ∪ T4 ∪ (T4 ×ˢ T5).biUnion fun z => S v z.2 (dual s u v z.1 z.2),
      fun Ω _ p hp κ W d φ N ε hε hN hh0 => ?_⟩
    obtain ⟨r, hr, t, ht, i⟩ := core W d φ h1 hsv h4 a4 h5 a5 hp
    have q' := hS v t (dual s u v r t) (dual_ne (a4 r hr).1 (a4 r hr).2 (a5 t ht).1 (a5 t ht).2)
      Ω p hp κ W d φ N ε hε (fun t' ht' => hN t' (mem_union_right _
        (mem_biUnion.2 ⟨(r, t), mem_product.2 ⟨hr, ht⟩, ht'⟩))) hh0
    have xs := hN s (by simp)
    have xu := hN u (by simp)
    have xv := hN v (by simp)
    have xr := hN r (by simp [hr])
    set q := QQ p W d φ s u v
    set q1 := QQ p W d φ v t (dual s u v r t)
    have g0 : 0 ≤ β - 1 := by linarith
    have c1 := mul_le_mul_of_nonneg_left (add_le_add xu xv) (sq_nonneg (β - 1))
    have c2 := mul_le_mul_of_nonneg_left xr (mul_nonneg g0 (by linarith : 0 ≤ β))
    have c3 := mul_le_mul_of_nonneg_left xv (by linarith : 0 ≤ β)
    have c4 := mul_le_mul_of_nonneg_left (add_le_add xs xv) g0
    have key : ε + β ^ 2 * (2 * N - q1) ≤ (β - 1) ^ 2 * (2 * N - q) := by linarith
    have M0 : (0 : ℝ) ≤ M * ε := by positivity
    have k2 : (2 * N - q1) ≤ β ^ 2 * (2 * N - q1) :=
      le_mul_of_one_le_left (by linarith) (by nlinarith)
    have k3 : (M + 1) * ε ≤ (β - 1) ^ 2 * (2 * N - q) := by linarith
    have k4 : 0 < (β - 1) ^ 2 * (2 * N - q) := lt_of_lt_of_le (by positivity) k3
    have k5 : 0 < 2 * N - q := pos_of_mul_pos_right k4 (sq_nonneg _)
    have k6 : (β - 1) ^ 2 * (2 * N - q) ≤ 2 * N - q :=
      mul_le_of_le_one_left k5.le (by nlinarith)
    push_cast; linarith

/-! ## B8 : one improvement step and the iteration -/
theorem improve {T0 : Finset ℚ} {β ε : ℝ} (hSD : SD T0 β) (h1 : 1 ≤ β) (h2 : β ≤ 2) (hε : 0 < ε) :
    ∃ T, SD T ((3 * β ^ 2 + 2 * β - 2) / (β ^ 2 + 3 * β - 2) + ε) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨T, hT⟩ := tree hSD h1 h2 M 0 2 1 (by norm_num)
  have hΔ : 2 ≤ β ^ 2 + 3 * β - 2 := by nlinarith
  have hK : 0 < 3 * β ^ 2 + 2 * β - 2 := by nlinarith
  set Δ := β ^ 2 + 3 * β - 2
  set K := 3 * β ^ 2 + 2 * β - 2
  have hb : 0 < K / Δ + ε := by positivity
  refine ⟨insert 0 T, fun Ω _ p hp κ W d φ => ?_⟩
  by_contra hcon
  push Not at hcon
  set h := hh p W d
  have hpos : 0 < h := lt_of_le_of_lt (mul_nonneg hb.le (xx_nonneg hp W d φ 0)) (hcon 0 (by simp))
  set N := h / (K / Δ + ε) with hNdef
  have hN : 0 < N := by positivity
  have hhN : h = (K / Δ + ε) * N := by rw [hNdef]; field_simp
  have := hT Ω p hp κ W d φ N (Δ * ε * N) (by positivity)
    (fun t ht => by
      rw [hNdef, le_div_iff₀ hb, mul_comm]; exact (hcon t (mem_insert_of_mem ht)).le)
    (by
      change K * N + Δ * ε * N ≤ Δ * h
      rw [hhN]; apply le_of_eq; field_simp)
  have q := QQ_nonneg hp W d φ 0 2 1
  have hM' : 1 < M * ε := by rwa [div_lt_iff₀ hε] at hM
  have : M * (Δ * ε * N) = (M * ε) * (Δ * N) := by ring
  have : Δ * N < (M * ε) * (Δ * N) := lt_mul_of_one_lt_left (by positivity) hM'
  nlinarith

lemma root_bounds {α : ℝ} (h1 : 1 < α) (hα : α ^ 3 - 4 * α + 2 = 0) : 3 / 2 < α ∧ α < 2 := by
  constructor
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h)]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h)]

theorem iterate {α : ℝ} (h1 : 1 < α) (hα : α ^ 3 - 4 * α + 2 = 0) (n : ℕ) :
    ∃ T, SD T (α + (3 / 4) ^ n * (2 - α)) := by
  obtain ⟨ha, hb⟩ := root_bounds h1 hα
  induction n with
  | zero => exact ⟨_, SD.base.mono (by simp)⟩
  | succ n ih =>
    obtain ⟨T, hT⟩ := ih
    have e1 : (0 : ℝ) < (3 / 4) ^ n := by positivity
    have e2 : ((3 : ℝ) / 4) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set δ := (3 / 4 : ℝ) ^ n * (2 - α) with hδ
    have d0 : 0 < δ := mul_pos e1 (by linarith)
    have d1 : δ ≤ 2 - α := mul_le_of_le_one_left (by linarith) e2
    obtain ⟨T', hT'⟩ := improve hT (by linarith) (by linarith) (show 0 < δ / 4 by linarith)
    refine ⟨T', hT'.mono ?_⟩
    have : (3 * (α + δ) ^ 2 + 2 * (α + δ) - 2) / ((α + δ) ^ 2 + 3 * (α + δ) - 2) ≤ α + δ / 2 := by
      rw [div_le_iff₀ (by nlinarith)]
      have id : (α + δ / 2) * ((α + δ) ^ 2 + 3 * (α + δ) - 2) - (3 * (α + δ) ^ 2 + 2 * (α + δ) - 2)
          = δ / 2 * ((α + δ) ^ 2 + (2 * α - 3) * (α + δ) + 2 * α ^ 2 - 6)
            + (α ^ 3 - 4 * α + 2) := by ring
      have : 0 ≤ (α + δ) ^ 2 + (2 * α - 3) * (α + δ) + 2 * α ^ 2 - 6 := by nlinarith
      have := mul_nonneg (by linarith : 0 ≤ δ / 2) this
      linarith
    have : (3 / 4 : ℝ) ^ (n + 1) * (2 - α) = 3 / 4 * δ := by rw [hδ]; ring
    linarith

/-! ## B9 : back to finite sets -/
/-- `π_r(x,y) = x + r y`, `π_∞(x,y) = y` (`none = ∞`). -/
def proj : Option ℚ → ℤ × ℤ → ℚ
  | none, g => g.2
  | some r, g => g.1 + r * g.2

def slope (t : ℚ) : Option ℚ := if t = 0 then none else some (1 / t - 1)

lemma slope_ne (t : ℚ) : slope t ≠ some (-1) := by
  unfold slope
  split_ifs with h
  · simp
  · simp [h]

lemma proj_slope (t : ℚ) : ∃ c : ℚ, ∀ g : ℤ × ℤ, (g.2 : ℚ) + t * (g.1 - g.2) = c * proj (slope t) g := by
  unfold slope
  split_ifs with h
  · exact ⟨1, fun g => by simp [proj, h]⟩
  · exact ⟨t, fun g => by simp only [proj]; field_simp; ring⟩

theorem SD.card {T : Finset ℚ} {β : ℝ} (hT : SD T β) (hβ : 0 ≤ β) (G : Finset (ℤ × ℤ))
    (hG : G.Nonempty) : ∃ t ∈ T, (#(G.image fun g => g.1 - g.2) : ℝ)
      ≤ (#(G.image (proj (slope t))) : ℝ) ^ β := by
  set Δ := G.image fun g => g.1 - g.2 with hΔ
  have hne : Nonempty Δ := (hG.image _).to_subtype
  have sec : ∀ δ : ℤ, ∃ g : ℤ × ℤ, δ ∈ Δ → g ∈ G ∧ g.1 - g.2 = δ := by
    intro δ
    by_cases h : δ ∈ Δ
    · obtain ⟨g, h1, h2⟩ := mem_image.1 h; exact ⟨g, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using sec
  have pos : (0 : ℝ) < #Δ := Nat.cast_pos.2 (card_pos.2 (hG.image _))
  have hp : IsP (fun _ : Δ => (Fintype.card Δ : ℝ)⁻¹) :=
    ⟨fun _ => by positivity, by simp [pos.ne']⟩
  obtain ⟨t, ht, i⟩ := hT Δ _ hp Unit (fun _ => ()) (fun δ => ((δ : ℤ) : ℚ))
    (fun x => ((σ x.num).2 : ℚ))
  refine ⟨t, ht, ?_⟩
  have e0 : Ent (fun _ : Δ => (Fintype.card Δ : ℝ)⁻¹) (fun _ => ()) = 0 := by
    simp [Ent, pm, pos.ne']
  have e1 : hh (fun _ : Δ => (Fintype.card Δ : ℝ)⁻¹) (fun _ => ()) (fun δ => ((δ : ℤ) : ℚ))
      = log #Δ := by
    unfold hh
    rw [e0, ent_uniform _ (fun a b h => by
      simp only [Prod.mk.injEq, Int.cast_inj] at h; exact Subtype.ext h.1), Fintype.card_coe]
    simp
  have e2 : xx (fun _ : Δ => (Fintype.card Δ : ℝ)⁻¹) (fun _ => ()) (fun δ => ((δ : ℤ) : ℚ))
      (fun x => ((σ x.num).2 : ℚ)) t ≤ log #(G.image (proj (slope t))) := by
    unfold xx
    rw [e0, sub_zero]
    obtain ⟨c, hc⟩ := proj_slope t
    refine (ent_le_log_card hp _ ((G.image (proj (slope t))).image fun y => (c * y, ())) ?_).trans
      (log_le_log (Nat.cast_pos.2 (card_pos.2 ((hG.image _).image _))) (Nat.cast_le.2 card_image_le))
    rintro ⟨δ, hδ⟩
    obtain ⟨g1, g2⟩ := hσ δ hδ
    refine mem_image.2 ⟨_, mem_image_of_mem _ g1, ?_⟩
    have e : ((δ : ℤ) : ℚ) = (σ δ).1 - (σ δ).2 := by rw [← Int.cast_sub, g2]
    change (c * proj (slope t) (σ δ), ()) = (((σ ((δ : ℤ) : ℚ).num).2 : ℚ) + t * ((δ : ℤ) : ℚ), ())
    rw [← hc, Rat.num_intCast, e]
  rw [e1] at i
  have pos' : (0 : ℝ) < #(G.image (proj (slope t))) := Nat.cast_pos.2 (card_pos.2 (hG.image _))
  rw [← log_le_log_iff pos (by positivity), log_rpow pos']
  exact i.trans (mul_le_mul_of_nonneg_left e2 hβ)

/-- **Katz–Tao, finite rational slopes, constant 1.** -/
theorem katz_tao {α β : ℝ} (h1 : 1 < α) (hα : α ^ 3 - 4 * α + 2 = 0) (hβ : α < β) :
    ∃ R : Finset (Option ℚ), R.Nonempty ∧ some (-1) ∉ R ∧ ∀ G : Finset (ℤ × ℤ),
      (#(G.image fun g => g.1 - g.2) : ℝ)
        ≤ ((R.sup fun r => #(G.image (proj r)) : ℕ) : ℝ) ^ β := by
  have hb := (root_bounds h1 hα).2
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (β - α) / (2 - α) from
    div_pos (by linarith) (by linarith)) (show (3 / 4 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by linarith)] at hn
  obtain ⟨T, hT⟩ := iterate h1 hα n
  have hT : SD T β := hT.mono (by linarith)
  obtain ⟨t0, ht0, _⟩ := hT.card (by linarith) {0} (by simp)
  refine ⟨T.image slope, ⟨_, mem_image_of_mem _ ht0⟩, fun h => ?_, fun G => ?_⟩
  · obtain ⟨t, _, ht⟩ := mem_image.1 h; exact slope_ne t ht
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simp; positivity
  obtain ⟨t, ht, i⟩ := hT.card (by linarith) G hG
  refine i.trans (rpow_le_rpow (by positivity) (Nat.cast_le.2 ?_) (by linarith))
  exact Finset.le_sup (f := fun r => #(G.image (proj r))) (mem_image_of_mem _ ht)

end KatzTao
