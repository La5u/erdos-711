module


public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Finite estimates for Erdős problem 711

The prime-row bound counts progressions surviving row deletions. The quotient
and overlap bounds control the incidences used in the blockwise Hall argument.
-/

public section

open Finset
open scoped BigOperators

namespace Erdos711

/-- A nonzero difference shorter than `Q²` has at most one prime divisor above `Q`. -/
private theorem short_prime_unique {Q : ℝ} {a : ℤ} {p q : ℕ}
    (hQ : 0 < Q) (hshort : (a.natAbs : ℝ) < Q ^ 2) (ha : a ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hpQ : Q < p) (hqQ : Q < q)
    (hpa : (p : ℤ) ∣ a) (hqa : (q : ℤ) ∣ a) : p = q := by
  by_contra hpq
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  have hpd : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hpa
  have hqd : q ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hqa
  have hproduct : p * q ≤ a.natAbs := Nat.le_of_dvd
    (Int.natAbs_pos.mpr ha) (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
  have hcast : (p : ℝ) * (q : ℝ) ≤ a.natAbs := by exact_mod_cast hproduct
  have hlarge : Q * Q < (p : ℝ) * (q : ℝ) :=
    (mul_lt_mul_of_pos_right hpQ hQ).trans
      (mul_lt_mul_of_pos_left hqQ (lt_trans hQ hpQ))
  linarith [pow_two Q]

private def residuePairs (V : Finset ℤ) (p : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  (V ×ˢ V).filter fun xy => (p : ℤ) ∣ k * xy.1 - xy.2

private def residueSize (V : Finset ℤ) (p : ℕ) (a : ZMod p) : ℕ :=
  (V.filter fun (x : ℤ) => (x : ZMod p) = a).card

/-- Group the pairs by the residue of their first coordinate. -/
private theorem card_residuePairs (V : Finset ℤ) (p : ℕ) [NeZero p] (k : ℤ) :
    (residuePairs V p k).card =
      ∑ a : ZMod p, residueSize V p a * residueSize V p ((k : ZMod p) * a) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun xy : ℤ × ℤ => (xy.1 : ZMod p))
    (t := univ) (by simp)]
  apply sum_congr rfl
  intro a _
  unfold residueSize
  rw [← card_product]
  apply congrArg Finset.card
  ext ⟨x, y⟩
  have hcast : (p : ℤ) ∣ k * x - y ↔ (k : ZMod p) * (x : ZMod p) = (y : ZMod p) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, sub_eq_zero]
  simp only [residuePairs, mem_filter, mem_product, hcast]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, h⟩, hxa⟩
    exact ⟨⟨hx, hxa⟩, ⟨hy, h.symm.trans (congrArg _ hxa)⟩⟩
  · rintro ⟨⟨hx, hxa⟩, ⟨hy, hya⟩⟩
    exact ⟨⟨⟨hx, hy⟩, (congrArg _ hxa).trans hya.symm⟩, hxa⟩

/-- The doubling pair count is bounded by twice the congruent pair count. -/
private theorem card_doubling_pairs_le (V : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    (residuePairs V p 2).card ≤ 2 * (residuePairs V p 1).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let m := residueSize V p
  rw [card_residuePairs, card_residuePairs]
  simp only [Int.cast_ofNat, Int.cast_one, one_mul]
  change (∑ a : ZMod p, m a * m (2 * a)) ≤ 2 * ∑ a : ZMod p, m a * m a
  let N := ∑ a : ZMod p, m a * m a
  by_cases hp2 : p = 2
  · have hcard : (univ : Finset (ZMod p)).card = 2 := by simpa [ZMod.card] using hp2
    calc
      (∑ a : ZMod p, m a * m (2 * a)) ≤ ∑ _ : ZMod p, N := by
        apply sum_le_sum
        intro a _
        have h₁ : m a * m a ≤ N := single_le_sum (f := fun a => m a * m a) (fun _ _ => Nat.zero_le _) (mem_univ a)
        have h₂ : m (2 * a) * m (2 * a) ≤ N :=
          single_le_sum (f := fun a => m a * m a) (fun _ _ => Nat.zero_le _) (mem_univ (2 * a))
        rcases le_total (m a) (m (2 * a)) with h | h
        · exact (Nat.mul_le_mul_right _ h).trans h₂
        · exact (Nat.mul_le_mul_left _ h).trans h₁
      _ = 2 * N := by simp [hcard]
  · have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
    have hreindex : (∑ a : ZMod p, m (2 * a) * m (2 * a)) = N := by
      refine sum_bij' (fun a _ => 2 * a) (fun a _ => 2⁻¹ * a)
        (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro a _
        rw [← mul_assoc, inv_mul_cancel₀ htwo, one_mul]
      · intro a _
        rw [← mul_assoc, mul_inv_cancel₀ htwo, one_mul]
      · simp
    have hsum : (∑ a : ZMod p, 2 * (m a * m (2 * a))) ≤
        ∑ a : ZMod p, (m a * m a + m (2 * a) * m (2 * a)) := by
      apply sum_le_sum
      intro a _
      nlinarith only [sq_nonneg ((m a : ℤ) - m (2 * a))]
    rw [← mul_sum, sum_add_distrib, hreindex] at hsum
    change 2 * (∑ a : ZMod p, m a * m (2 * a)) ≤ N + N at hsum
    omega

private def primePairs (S : Finset ℕ) (V : Finset ℤ) (k : ℤ) : Finset (Σ _ : ℕ, ℤ × ℤ) :=
  S.sigma fun p => residuePairs V p k

private theorem card_primePairs_two_le (S : Finset ℕ) (V : Finset ℤ)
    (hprime : ∀ p ∈ S, p.Prime) :
    (primePairs S V 2).card ≤ 2 * (primePairs S V 1).card := by
  simp only [primePairs, card_sigma, mul_sum]
  exact sum_le_sum fun p hp => card_doubling_pairs_le V (hprime p hp)

/-- Diagonal pairs occur for every prime. Each off-diagonal pair occurs at most once. -/
private theorem card_primePairs_one_le (S : Finset ℕ) (V : Finset ℤ) {Q : ℝ}
    (hQ : 0 < Q) (hprime : ∀ p ∈ S, p.Prime) (hscale : ∀ p ∈ S, Q < (p : ℝ))
    (hdiam : ∀ x ∈ V, ∀ y ∈ V, ((x - y).natAbs : ℝ) < Q ^ 2) :
    (primePairs S V 1).card ≤ S.card * V.card + V.card ^ 2 := by
  let f (z : Σ _ : ℕ, ℤ × ℤ) : (ℕ × ℤ) ⊕ (ℤ × ℤ) :=
    if z.2.1 = z.2.2 then Sum.inl (z.1, z.2.1) else Sum.inr z.2
  have hmem {z : Σ _ : ℕ, ℤ × ℤ} (hz : z ∈ primePairs S V 1) :
      z.1 ∈ S ∧ z.2.1 ∈ V ∧ z.2.2 ∈ V ∧ (z.1 : ℤ) ∣ z.2.1 - z.2.2 := by
    simpa [primePairs, residuePairs, and_assoc] using hz
  have h := card_le_card_of_injOn (s := primePairs S V 1)
    (t := (S ×ˢ V).disjSum (V ×ˢ V)) f
    (by
      intro z hz
      obtain ⟨hp, hx, hy, _⟩ := hmem hz
      by_cases he : z.2.1 = z.2.2 <;> simp [f, he, hp, hx, hy]) (by
      rintro ⟨p, x, y⟩ hz ⟨q, u, v⟩ hw he
      obtain ⟨hp, hx, hy, hd⟩ := hmem hz
      obtain ⟨hq, _, _, hd'⟩ := hmem hw
      by_cases hxy : x = y <;> by_cases huv : u = v
      · simp [f, hxy, huv] at he
        obtain ⟨rfl, rfl⟩ := he
        simp_all
      · simp [f, hxy, huv] at he
      · simp [f, hxy, huv] at he
      · simp [f, hxy, huv] at he
        obtain ⟨rfl, rfl⟩ := he
        have hpq := short_prime_unique hQ (hdiam x hx y hy) (sub_ne_zero.mpr hxy)
          (hprime p hp) (hprime q hq) (hscale p hp) (hscale q hq) hd hd'
        subst q
        rfl)
  simpa [pow_two] using h

private def rowHits (S : Finset ℕ) (V : Finset ℤ) (P : ℕ → Finset ℤ) :
    Finset (ℤ × (ℕ × ℕ)) :=
  (V ×ˢ (S ×ˢ S)).filter (fun x => x.2.1 ≠ x.2.2 ∧ x.1 ∈ P x.2.1 ∧ x.1 ∈ P x.2.2)

private theorem rowHits_lower (S : Finset ℕ) (V : Finset ℤ) (P : ℕ → Finset ℤ) (l : ℕ)
    (hcard : ∀ p ∈ S, (P p).card = l)
    (hdel : ∀ p ∈ S, 64 * (P p \ V).card ≤ l)
    (hsmall : 4 * V.card < S.card * l) :
    (S.card * l)^2 ≤ 2 * V.card * (rowHits S V P).card := by
  let rows (u : ℤ) := S.filter (fun p => u ∈ P p)
  let b (u : ℤ) := (rows u).card
  let I := ∑ u ∈ V, b u
  let N := S.card * l
  have hI : I = ∑ p ∈ S, (P p ∩ V).card := by
    simp only [I, b, rows, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have heq : P p ∩ V = V.filter (fun u => u ∈ P p) := by
      ext u
      simp [and_comm]
    rw [heq, Finset.sum_filter]
  have hN : (∑ _p ∈ S, l) = N := by simp [N]
  have hIupper : I ≤ N := by
    rw [hI, ← hN]
    apply Finset.sum_le_sum
    intro p hp
    rw [← hcard p hp]
    exact Finset.card_le_card Finset.inter_subset_left
  have hIlower : 7 * N ≤ 8 * I := by
    rw [hI, ← hN, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hsplit := Finset.card_sdiff_add_card_inter (P p) V
    rw [hcard p hp] at hsplit
    have hmiss := hdel p hp
    omega
  have hoff : (rowHits S V P).card = ∑ u ∈ V, (rows u).offDiag.card := by
    have hf (u : ℤ) : (rows u).offDiag =
        (S ×ˢ S).filter (fun z => z.1 ≠ z.2 ∧ u ∈ P z.1 ∧ u ∈ P z.2) := by
      ext z
      simp only [rows, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
      tauto
    simp only [rowHits, hf, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  have hsquares : (∑ u ∈ V, b u ^ 2) = (rowHits S V P).card + I := by
    change (∑ u ∈ V, b u ^ 2) = (rowHits S V P).card + ∑ u ∈ V, b u
    rw [hoff, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := rows u ×ˢ rows u) (p := fun z => z.1 = z.2)
    have hnot : (rows u ×ˢ rows u).filter (fun z => ¬ z.1 = z.2) = (rows u).offDiag := by
      ext z
      simp [and_assoc]
    rw [← Finset.diag_eq_filter, hnot, Finset.diag_card, Finset.card_product] at hsplit
    simpa [b, pow_two, Nat.add_comm] using hsplit.symm
  have hCauchy : I ^ 2 ≤ V.card * ((rowHits S V P).card + I) := by
    rw [← hsquares]
    exact sq_sum_le_card_mul_sum_sq (s := V) (f := b)
  have hsmall' : 4 * V.card ≤ N := hsmall.le
  have hscaledSq := Nat.pow_le_pow_left hIlower 2
  have hscaledMI := Nat.mul_le_mul hsmall' hIupper
  change N ^ 2 ≤ _
  nlinarith only [hscaledSq, hscaledMI, hCauchy, Nat.zero_le (N ^ 2)]

private theorem row_steps (p : ℕ) (b : ℤ) (l : ℕ) (V : Finset ℤ)
    (hl : 32 ≤ l) (hp : 0 < p) (j : Fin l)
    (hdel : 64 * ((Finset.univ.image (fun i : Fin l => (p : ℤ) * (b + (i.val : ℤ)))) \ V).card ≤ l) :
    ∃ T : Finset ℤ, l ≤ 8 * T.card ∧ ∀ t ∈ T, t ≠ 0 ∧ (p : ℤ) ∣ t ∧
      (p : ℤ) * (b + (j.val : ℤ)) + t ∈ V ∧
      (p : ℤ) * (b + (j.val : ℤ)) + 2 * t ∈ V ∧
      (p : ℤ) * (b + (j.val : ℤ)) + t ∈
        Finset.univ.image (fun i : Fin l => (p : ℤ) * (b + (i.val : ℤ))) ∧
      (p : ℤ) * (b + (j.val : ℤ)) + 2 * t ∈
        Finset.univ.image (fun i : Fin l => (p : ℤ) * (b + (i.val : ℤ))) := by
  let R := Finset.univ.image (fun i : Fin l => (p : ℤ) * (b + (i.val : ℤ)))
  change 64 * (R \ V).card ≤ l at hdel
  let n := l / 4 - 1
  let A := Finset.range n
  let d : ℤ := if 2 * j.val ≤ l then 1 else -1
  have hd : d = 1 ∨ d = -1 := by
    unfold d
    split <;> simp_all
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
  have hd' : d ≠ 0 := by rcases hd with h | h <;> simp [h]
  let u := (p : ℤ) * (b + (j.val : ℤ))
  let step (k : ℕ) := (p : ℤ) * (d * ((k : ℤ) + 1))
  let endpoint (a : ℤ) (k : ℕ) := u + a * step k
  have hrow (a : ℤ) (ha : a = 1 ∨ a = 2) {k : ℕ} (hk : k ∈ A) :
      endpoint a k ∈ R := by
    have hk' : k < l / 4 - 1 := Finset.mem_range.mp hk
    have hj := j.isLt
    let x := (j.val : ℤ) + a * (d * ((k : ℤ) + 1))
    have hx : 0 ≤ x ∧ x < (l : ℤ) := by
      unfold x d
      split <;> rcases ha with rfl | rfl <;> simp only [Int.reduceNeg, one_mul, neg_one_mul] <;> omega
    let i : Fin l := ⟨x.toNat, by omega⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
    have hi : (i.val : ℤ) = x := Int.toNat_of_nonneg hx.1
    rw [hi]
    unfold endpoint u step x
    ring
  have hstep : Function.Injective step := by
    intro k k' h
    have h' := mul_left_cancel₀ hp' h
    have h'' := mul_left_cancel₀ hd' h'
    omega
  have hendpoint (a : ℤ) (ha : a ≠ 0) : Function.Injective (endpoint a) := by
    intro k k' h
    exact hstep (mul_left_cancel₀ ha (add_left_cancel h))
  have hfilter (B : Finset ℕ) (hB : B ⊆ A) (a : ℤ) (ha : a = 1 ∨ a = 2) :
      B.card ≤ (B.filter fun k => endpoint a k ∈ V).card + (R \ V).card := by
    have hsub : (B.filter fun k => endpoint a k ∈ V) ⊆ B := Finset.filter_subset _ _
    have hsplit := Finset.card_sdiff_add_card_eq_card hsub
    have hinj : (B \ (B.filter fun k => endpoint a k ∈ V)).card ≤ (R \ V).card := by
      apply Finset.card_le_card_of_injOn (endpoint a)
      · intro k hk
        have hmem := Finset.mem_sdiff.mp hk
        exact Finset.mem_sdiff.mpr ⟨hrow a ha (hB hmem.1), fun hv =>
          hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hv⟩)⟩
      · exact (hendpoint a (by rcases ha with h | h <;> simp [h])).injOn
    omega
  let B := A.filter fun k => endpoint 1 k ∈ V
  let C := B.filter fun k => endpoint 2 k ∈ V
  have hB : A.card ≤ B.card + (R \ V).card := hfilter A (fun _ h => h) 1 (Or.inl rfl)
  have hC : B.card ≤ C.card + (R \ V).card :=
    hfilter B (Finset.filter_subset _ _) 2 (Or.inr rfl)
  have hA : A.card = l / 4 - 1 := Finset.card_range _
  refine ⟨C.image step, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hstep]
    omega
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht
    have h₁ := Finset.mem_filter.mp (Finset.mem_filter.mp hk).1
    have h₂ := (Finset.mem_filter.mp hk).2
    have hne : step k ≠ 0 := by
      exact mul_ne_zero hp' (mul_ne_zero hd' (by omega))
    exact ⟨hne, ⟨d * ((k : ℤ) + 1), rfl⟩, by simpa [endpoint, u] using h₁.2,
      h₂, by simpa only [endpoint, u, one_mul] using hrow 1 (Or.inl rfl) h₁.1,
      hrow 2 (Or.inr rfl) h₁.1⟩

/-- The selected row of `l` consecutive multiples with initial quotient `b p`. -/
@[expose] def primeRow (l : ℕ) (b : ℕ → ℤ) (p : ℕ) : Finset ℤ :=
  univ.image fun i : Fin l => (p : ℤ) * (b p + (i.val : ℤ))

private theorem card_primeRow (l : ℕ) (b : ℕ → ℤ) {p : ℕ} (hp : 0 < p) :
    (primeRow l b p).card = l := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold primeRow
  rw [card_image_of_injective]
  · simp
  · intro j k h
    apply Fin.ext
    exact_mod_cast add_left_cancel (mul_left_cancel₀ hp' h)

/-- Apart from the large-union case, the two size regimes give explicit
quadratic and cubic bounds with constant 64. The diameter hypothesis suffices
for any finite set of integers, including any finite interval. -/
theorem _root_.prime_row_deletion_bound
    (S : Finset ℕ) (I V : Finset ℤ) (Q : ℝ) (l : ℕ) (b : ℕ → ℤ)
    (hQ : 0 < Q) (hl : 32 ≤ l) (hV : V ⊆ I)
    (hdiam : ∀ x ∈ I, ∀ y ∈ I, ((x - y).natAbs : ℝ) < Q ^ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ Q < (p : ℝ) ∧ (p : ℝ) ≤ 2 * Q)
    (hrow : ∀ p ∈ S, primeRow l b p ⊆ I)
    (hdel : ∀ p ∈ S, 64 * (primeRow l b p \ V).card ≤ l) :
    S.card * l ≤ 4 * V.card ∨
      (V.card ≤ S.card ∧ S.card * l ^ 3 ≤ V.card ^ 2 * 64) ∨
      (S.card < V.card ∧ S.card ^ 2 * l ^ 3 ≤ V.card ^ 3 * 64) := by
  classical
  by_cases hlarge : S.card * l ≤ 4 * V.card
  · exact Or.inl hlarge
  right
  let P := primeRow l b
  let H := rowHits S V P
  let s := S.card
  let M := V.card
  have hsmall : 4 * M < s * l := lt_of_not_ge hlarge
  have hs : 0 < s := by
    by_contra! h
    have hz : s = 0 := Nat.eq_zero_of_le_zero h
    simp [hz] at hsmall
  have hdV : ∀ x ∈ V, ∀ y ∈ V, ((x - y).natAbs : ℝ) < Q ^ 2 :=
    fun x hx y hy => hdiam x (hV hx) y (hV hy)
  have hcard : ∀ p ∈ S, (P p).card = l :=
    fun p hp => card_primeRow l b (hS p hp).1.pos
  have hH : (s * l) ^ 2 ≤ 2 * M * H.card := rowHits_lower S V P l hcard hdel hsmall
  have hmem {z : ℤ × (ℕ × ℕ)} (hz : z ∈ H) :
      z.1 ∈ V ∧ z.2.1 ∈ S ∧ z.2.2 ∈ S ∧ z.2.1 ≠ z.2.2 ∧
        z.1 ∈ P z.2.1 ∧ z.1 ∈ P z.2.2 := by
    simpa [H, rowHits, and_assoc] using hz
  have hdvd {u : ℤ} {p : ℕ} (hu : u ∈ P p) : (p : ℤ) ∣ u := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact dvd_mul_right _ _
  -- Extend each ordered intersection by many signed steps in the second row.
  have hex (z : H) : ∃ T : Finset ℤ, l ≤ 8 * T.card ∧
      ∀ t ∈ T, t ≠ 0 ∧ (z.val.2.2 : ℤ) ∣ t ∧
        z.val.1 + t ∈ V ∧ z.val.1 + 2 * t ∈ V ∧
        z.val.1 + t ∈ P z.val.2.2 ∧ z.val.1 + 2 * t ∈ P z.val.2.2 := by
    obtain ⟨_, _, he, _, _, hu⟩ := hmem z.property
    obtain ⟨i, _, hi⟩ := mem_image.mp hu
    obtain ⟨T, hT, hsteps⟩ := row_steps z.val.2.2 (b z.val.2.2) l V hl
      (hS _ he).1.pos i (hdel _ he)
    refine ⟨T, hT, fun t ht => ?_⟩
    obtain ⟨hne, hdiv, hx, hy, hxP, hyP⟩ := hsteps t ht
    rw [hi] at hx hy hxP hyP
    exact ⟨hne, hdiv, hx, hy, hxP, hyP⟩
  choose T hT hsteps using hex
  let W := (univ : Finset H).sigma T
  have hW : H.card * l ≤ 8 * W.card := by
    have hsum := sum_le_sum (s := (univ : Finset H)) (fun z _ => hT z)
    simpa [W, card_sigma, mul_sum, mul_comm l] using hsum
  -- A pair of successive endpoints and the first prime determine the witness.
  let f (z : Σ _ : H, ℤ) : Σ _ : ℕ, ℤ × ℤ :=
    ⟨z.1.val.2.1, z.1.val.1 + z.2, z.1.val.1 + 2 * z.2⟩
  have hmap : Set.MapsTo f (W : Set (Σ _ : H, ℤ)) (primePairs S V 2) := by
    intro z hz
    have ht : z.2 ∈ T z.1 := (mem_sigma.mp hz).2
    obtain ⟨_, hp, _, _, hu, _⟩ := hmem z.1.property
    obtain ⟨_, _, hx, hy, _, _⟩ := hsteps z.1 z.2 ht
    refine mem_sigma.mpr ⟨hp, mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_⟩⟩
    change (z.1.val.2.1 : ℤ) ∣ 2 * (z.1.val.1 + z.2) - (z.1.val.1 + 2 * z.2)
    rw [show 2 * (z.1.val.1 + z.2) - (z.1.val.1 + 2 * z.2) = z.1.val.1 by ring]
    exact hdvd hu
  have hinj : Set.InjOn f (W : Set (Σ _ : H, ℤ)) := by
    rintro ⟨z, t⟩ hzt ⟨z', t'⟩ hz't' hEq
    have ht : t ∈ T z := (mem_sigma.mp hzt).2
    have ht' : t' ∈ T z' := (mem_sigma.mp hz't').2
    obtain ⟨h0, hedvd, _, _, hx, hy⟩ := hsteps z t ht
    obtain ⟨_, hedvd', _, _, _, _⟩ := hsteps z' t' ht'
    have hp : z.val.2.1 = z'.val.2.1 := congrArg Sigma.fst hEq
    have hxEq : z.val.1 + t = z'.val.1 + t' :=
      congrArg (fun w : Σ _ : ℕ, ℤ × ℤ => w.2.1) hEq
    have hyEq : z.val.1 + 2 * t = z'.val.1 + 2 * t' :=
      congrArg (fun w : Σ _ : ℕ, ℤ × ℤ => w.2.2) hEq
    have htt' : t = t' := by omega
    have huu' : z.val.1 = z'.val.1 := by omega
    have he := (hmem z.property).2.2.1
    have he' := (hmem z'.property).2.2.1
    have hshort : (t.natAbs : ℝ) < Q ^ 2 := by
      have hd := hdiam _ (hrow _ he hy) _ (hrow _ he hx)
      rwa [show z.val.1 + 2 * t - (z.val.1 + t) = t by ring] at hd
    have heEq := short_prime_unique hQ hshort h0 (hS _ he).1 (hS _ he').1
      (hS _ he).2.1 (hS _ he').2.1 hedvd (by simpa [htt'] using hedvd')
    have hzEq : z = z' := Subtype.ext (Prod.ext huu' (Prod.ext hp heEq))
    cases hzEq
    cases htt'
    rfl
  have hupper : W.card ≤ 2 * (s * M + M ^ 2) :=
    (card_le_card_of_injOn f hmap hinj).trans <|
      (card_primePairs_two_le S V (fun p hp => (hS p hp).1)).trans <|
        Nat.mul_le_mul_left 2 (card_primePairs_one_le S V hQ
          (fun p hp => (hS p hp).1) (fun p hp => (hS p hp).2.1) hdV)
  have hbound : s ^ 2 * l ^ 3 ≤ 32 * M * (s * M + M ^ 2) := by
    calc
      s ^ 2 * l ^ 3 = (s * l) ^ 2 * l := by ring
      _ ≤ (2 * M * H.card) * l := Nat.mul_le_mul_right l hH
      _ = (2 * M) * (H.card * l) := by ring
      _ ≤ (2 * M) * (8 * W.card) := Nat.mul_le_mul_left _ hW
      _ ≤ (2 * M) * (8 * (2 * (s * M + M ^ 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hupper)
      _ = _ := by ring
  by_cases hMs : M ≤ s
  · left
    refine ⟨hMs, Nat.le_of_mul_le_mul_left ?_ hs⟩
    have hMM : M ^ 2 ≤ s * M := by
      simpa [pow_two] using Nat.mul_le_mul_right M hMs
    calc
      s * (s * l ^ 3) = s ^ 2 * l ^ 3 := by ring
      _ ≤ 32 * M * (s * M + M ^ 2) := hbound
      _ ≤ 32 * M * (s * M + s * M) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hMM _)
      _ = s * (M ^ 2 * 64) := by ring
  · right
    refine ⟨lt_of_not_ge hMs, hbound.trans ?_⟩
    have hsM : s * M ≤ M ^ 2 := by
      simpa [pow_two] using Nat.mul_le_mul_right M (le_of_lt (lt_of_not_ge hMs))
    calc
      32 * M * (s * M + M ^ 2) ≤ 32 * M * (M ^ 2 + M ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hsM _)
      _ = M ^ 3 * 64 := by ring

end Erdos711

/-- The number of multiples of a positive integer `e` in an interval of
`l` consecutive integers is at most `l / e + 1`, in cleared-denominator form. -/
theorem quotient_interval_divisibility_mean (a e : ℤ) (l : ℕ) (he : 1 ≤ e) :
    e * (((Ico a (a + (l : ℤ))).filter (fun z => e ∣ z)).card : ℤ) ≤ (l : ℤ) + e := by
  let S := (Ico a (a + (l : ℤ))).filter (fun z => e ∣ z)
  have he' : 0 < e := by omega
  have hc : S.card ≤ (Ioc ((a - 1) / e) ((a + (l : ℤ) - 1) / e)).card := by
    apply card_le_card_of_injOn (fun z : ℤ => z / e)
    · intro z hz
      have hz' := mem_filter.mp (show z ∈ S from hz)
      have hzI := mem_Ico.mp hz'.1
      refine mem_Ioc.mpr ⟨(Int.ediv_lt_iff_lt_mul he').mpr ?_, ?_⟩
      · rw [Int.ediv_mul_cancel hz'.2]
        omega
      · exact Int.ediv_le_ediv he' (by omega)
    · intro x hx y hy hxy
      have hx' := Int.ediv_mul_cancel (mem_filter.mp (show x ∈ S from hx)).2
      have hy' := Int.ediv_mul_cancel (mem_filter.mp (show y ∈ S from hy)).2
      exact hx'.symm.trans ((congrArg (· * e) hxy).trans hy')
  have hq : (a - 1) / e ≤ (a + (l : ℤ) - 1) / e :=
    Int.ediv_le_ediv he' (by omega)
  rw [Int.card_Ioc] at hc
  change e * (S.card : ℤ) ≤ _
  have hc' : (S.card : ℤ) ≤ (a + (l : ℤ) - 1) / e - (a - 1) / e := by omega
  calc
    e * (S.card : ℤ) ≤ e * ((a + (l : ℤ) - 1) / e - (a - 1) / e) :=
      Int.mul_le_mul_of_nonneg_left hc' he'.le
    _ = e * ((a + (l : ℤ) - 1) / e) - e * ((a - 1) / e) := by rw [mul_sub]
    _ ≤ (l : ℤ) + e := by
      have h₁ := Int.emod_add_mul_ediv (a - 1) e
      have h₂ := Int.emod_add_mul_ediv (a + (l : ℤ) - 1) e
      have h₃ := Int.emod_lt_of_pos (a - 1) he'
      have h₄ := Int.emod_nonneg (a + (l : ℤ) - 1) (ne_of_gt he')
      omega

/-- If each point of a finite union belongs to at most `B` members of
the family, the sum of the member sizes is at most `B` times the union size. -/
theorem fibre_overlap_union_bound {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (V : ι → Finset α) (B : ℕ)
    (hB : ∀ x ∈ s.biUnion V, (s.filter (fun i => x ∈ V i)).card ≤ B) :
    (∑ i ∈ s, (V i).card) ≤ B * (s.biUnion V).card := by
  classical
  calc
    (∑ i ∈ s, (V i).card) =
        ∑ i ∈ s, ∑ x ∈ s.biUnion V, if x ∈ V i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      have hV : (s.biUnion V).filter (fun x => x ∈ V i) = V i := by
        ext x
        exact mem_filter.trans ⟨And.right, fun hx => ⟨mem_biUnion.mpr ⟨i, hi, hx⟩, hx⟩⟩
      simp [hV]
    _ = ∑ x ∈ s.biUnion V, (s.filter (fun i => x ∈ V i)).card := by
      rw [sum_comm]
      simp only [← sum_filter, ← card_eq_sum_ones]
    _ ≤ ∑ _x ∈ s.biUnion V, B := sum_le_sum hB
    _ = B * (s.biUnion V).card := by simp [Nat.mul_comm]

/-- The local Hall inequalities in pairwise disjoint blocks give one
injective assignment of a multiple to each modulus from `1` through `n`. -/
theorem disjoint_block_hall_matching {ι : Type*} (n : ℕ)
    (I : Finset ι) (E : ι → Finset ℕ) (J : Finset ℤ) (blocks : ι → Finset ℤ)
    (hcover : I.biUnion E = Icc 1 n)
    (hblocks : ∀ i ∈ I, blocks i ⊆ J)
    (hdisj : (I : Set ι).PairwiseDisjoint blocks)
    (hHall : ∀ i ∈ I, ∀ D ⊆ E i, D.Nonempty →
      D.card ≤ (D.biUnion (fun d => (blocks i).filter (fun x => (d : ℤ) ∣ x))).card) :
    ∃ a : ↥(Icc 1 n : Finset ℕ) → ↥J, Function.Injective a ∧
      ∀ d, (d.val : ℤ) ∣ (a d).val := by
  classical
  have localMatch (i : ↥I) :
      ∃ f : ↥(E i.val) → ℤ, Function.Injective f ∧
        ∀ d, f d ∈ blocks i.val ∧ (d.val : ℤ) ∣ f d := by
    let P (d : ↥(E i.val)) := (blocks i.val).filter (fun x => (d.val : ℤ) ∣ x)
    have hall (D : Finset ↥(E i.val)) : D.card ≤ (D.biUnion P).card := by
      let S := D.image Subtype.val
      have hS : S ⊆ E i.val := by
        intro d hd
        obtain ⟨b, _, rfl⟩ := mem_image.mp hd
        exact b.property
      have hcard : S.card = D.card := card_image_of_injective D Subtype.val_injective
      have hUnion :
          S.biUnion (fun d => (blocks i.val).filter (fun x => (d : ℤ) ∣ x)) =
            D.biUnion P := by
        ext x
        simp only [S, P, mem_biUnion, mem_image]
        constructor
        · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
          exact ⟨d, hd, hx⟩
        · rintro ⟨d, hd, hx⟩
          exact ⟨d.val, ⟨d, hd, rfl⟩, hx⟩
      rw [← hcard, ← hUnion]
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h]
      · exact hHall i.val i.property S hS h
    obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp hall
    exact ⟨f, hf, fun d => mem_filter.mp (hm d)⟩
  choose f hf hm using localMatch
  have index (d : ↥(Icc 1 n : Finset ℕ)) : ∃ i : ↥I, d.val ∈ E i.val := by
    have hd : d.val ∈ I.biUnion E := hcover.symm ▸ d.property
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp hd
    exact ⟨⟨i, hi⟩, he⟩
  choose k hk using index
  let a (d : ↥(Icc 1 n : Finset ℕ)) : ↥J :=
    ⟨f (k d) ⟨d.val, hk d⟩, hblocks (k d).val (k d).property (hm (k d) _).1⟩
  refine ⟨a, ?_, fun d => (hm (k d) _).2⟩
  intro d d' h
  have hx : f (k d) ⟨d.val, hk d⟩ = f (k d') ⟨d'.val, hk d'⟩ :=
    congrArg Subtype.val h
  have hkEq : k d = k d' := by
    by_contra hne
    have hne' : (k d).val ≠ (k d').val := fun hval => hne (Subtype.ext hval)
    have hdis := hdisj (k d).property (k d').property hne'
    exact (disjoint_left.mp hdis (hm (k d) ⟨d.val, hk d⟩).1)
      (hx.symm ▸ (hm (k d') ⟨d'.val, hk d'⟩).1)
  have hsame : ∀ (i j : ↥I) (e : i = j) (u : ↥(E i.val)) (v : ↥(E j.val)),
      f i u = f j v → u.val = v.val := by
    intro i j e u v huv
    subst j
    exact congrArg Subtype.val (hf i huv)
  exact Subtype.ext (hsame (k d) (k d') hkEq ⟨d.val, hk d⟩ ⟨d'.val, hk d'⟩ hx)

#print axioms prime_row_deletion_bound
#print axioms quotient_interval_divisibility_mean
#print axioms fibre_overlap_union_bound
#print axioms disjoint_block_hall_matching
