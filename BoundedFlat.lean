import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Trace
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Order.Zorn
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Topology.Order.Compact

-- Source Audit09Jet
section

/-!
The second-order obstruction for cyclic WH SICs, in real scalar coordinates.
Inputs are stated frame, displacement and mixed Fourier identities. See
Audit09Boundedness.md for their derivation and the chart formulas.

The second derivative correction is arbitrary. No fourth moment assumption
on the tangent, curve, rank of the Jacobian or count of solutions is used.
-/

namespace Audit09Jet
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

/-- Purely imaginary even parts disappear by the bilinear frame identity. -/
theorem kernelOdd (R : V ≃ V) (f g : V → ℝ)
    (bilin : (∑ i, ((f i + f (R i))^2 - (g i + g (R i))^2)) = 0)
    (linear : ∀ i, 2 * (f i + f (R i)) = 0) :
    (∀ i, f (R i) = -f i) ∧ (∀ i, g (R i) = -g i) := by
  have fz (i : V) : f i + f (R i) = 0 := by linarith only [linear i]
  simp_rw [fz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_sub, sum_neg_distrib,
    neg_eq_zero] at bilin
  refine ⟨fun i => eq_neg_of_add_eq_zero_right (fz i), ?_⟩
  intro i
  have h := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j + g (R j)))).mp
    bilin i (mem_univ i)
  exact eq_neg_of_add_eq_zero_right (sq_eq_zero_iff.mp h)

/-- The sine matrix of the symplectic Fourier involution is skew-symmetric. -/
def sine (S : V → V → ℝ) (h : V → ℝ) (i : V) : ℝ := ∑ j, S i j * h j

theorem skewPair (S : V → V → ℝ) (skew : ∀ i j, S i j = -S j i)
    (x y : V → ℝ) :
    (∑ i, x i * sine S y i) = -(∑ i, sine S x i * y i) := by
  unfold sine
  simp_rw [mul_sum, sum_mul, ← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [skew j i]
  ring

/-- Only one pair of mixed Fourier equalities is needed for this cross term. -/
theorem cross (S : V → V → ℝ) (skew : ∀ i j, S i j = -S j i)
    (f g A : V → ℝ)
    (sf : ∀ i, sine S f i = -g i)
    (sga : ∀ i, sine S (fun j => g j * A j) i = -(f i * A i)) :
    (∑ i, (f i ^ 2 + g i ^ 2) * A i) = 0 := by
  have h := skewPair S skew f (fun i => g i * A i)
  simp_rw [sf, sga] at h
  have p (i : V) : (f i ^ 2 + g i ^ 2) * A i =
      -(f i * -(f i * A i)) - (-g i) * (g i * A i) := by ring
  simp_rw [p, sum_sub_distrib, sum_neg_distrib]
  linarith only [h]

/-- Normality to the real Jacobian image follows from the three mixed sums. -/
theorem normal (R : V ≃ V) (A r p : V → ℝ)
    (ea : ∀ i, A (R i) = A i) (er : ∀ i, r (R i) = r i)
    (za : (∑ i, A i * p i) = 0) (zr : (∑ i, r i * p i) = 0)
    (zp : (∑ i, p i) = 0) :
    (∑ i, (A i + r i - 1) * (2 * (p i + p (R i)))) = 0 := by
  have u : (∑ i, (A i + r i - 1) * p i) = 0 := by
    simp_rw [sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib, za, zr, zp]
    norm_num
  have v := R.sum_comp (fun i => (A i + r i - 1) * p i)
  simp only [ea, er, u] at v
  have split (i : V) : (A i + r i - 1) * (2 * (p i + p (R i))) =
      2 * ((A i + r i - 1) * p i + (A i + r i - 1) * p (R i)) := by ring
  simp_rw [split, ← mul_sum, sum_add_distrib, u, v]
  norm_num

/-- The nonnegative identity in the referee's proof, valid for any acceleration.
    The two fourth moments would cancel even without evaluating them. -/
theorem obstruction (d : ℝ) (A f g L : V → ℝ)
    (card : (Fintype.card V : ℝ) = d^2)
    (traceA : (∑ i, A i) = -d)
    (normA : (∑ i, A i ^ 2) = d^2)
    (mass : (∑ i, (f i ^ 2 + g i ^ 2)) = d*(d+1))
    (orth : (∑ i, (f i ^ 2 + g i ^ 2) * A i) = 0)
    (normL : (∑ i, (A i + (f i ^ 2 + g i ^ 2) - 1) * L i) = 0) :
    (∑ i, (A i + (f i ^ 2 + g i ^ 2) - 1) * (L i + 2*(A i - 1 + 2*g i^2))) =
      ∑ i, ((A i - 1 + 2*g i^2)^2 + (2*(f i * g i))^2) := by
  have p (i : V) :
      (A i + (f i ^ 2 + g i ^ 2) - 1) * (L i + 2*(A i - 1 + 2*g i^2)) =
        ((A i - 1 + 2*g i^2)^2 + (2*(f i * g i))^2)
        + (A i + (f i ^ 2 + g i ^ 2) - 1)*L i
        + A i^2 - 2*A i + 1
        + 2*((f i^2 + g i^2) * A i) - 2*(f i^2 + g i^2) := by ring
  simp_rw [p]
  rw [sum_sub_distrib, ← mul_sum, mass, sum_add_distrib, ← mul_sum, orth,
      sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card, sum_sub_distrib,
      ← mul_sum, traceA, sum_add_distrib, normA, sum_add_distrib, normL]
  ring

/-- A second-order correction forces the two pointwise identities
    A=1-2g² and fg=0. -/
theorem pointwise (d : ℝ) (A f g L : V → ℝ)
    (card : (Fintype.card V : ℝ) = d^2)
    (traceA : (∑ i, A i) = -d)
    (normA : (∑ i, A i ^ 2) = d^2)
    (mass : (∑ i, (f i ^ 2 + g i ^ 2)) = d*(d+1))
    (orth : (∑ i, (f i ^ 2 + g i ^ 2) * A i) = 0)
    (normL : (∑ i, (A i + (f i ^ 2 + g i ^ 2) - 1) * L i) = 0)
    (correct : ∀ i, L i + 2*(A i - 1 + 2*g i^2) = 0) :
    (∀ i, A i = 1 - 2*g i^2) ∧ (∀ i, f i * g i = 0) := by
  have e := obstruction d A f g L card traceA normA mass orth normL
  simp only [correct, mul_zero, sum_const_zero] at e
  have h (i : V) := (sum_eq_zero_iff_of_nonneg
      (fun j _ => add_nonneg (sq_nonneg (A j - 1 + 2*g j^2))
        (sq_nonneg (2*(f j * g j))))).mp e.symm i (mem_univ i)
  constructor
  · intro i
    have q : (A i - 1 + 2*g i^2)^2 = 0 := by
      linarith only [h i, sq_nonneg (A i - 1 + 2*g i^2), sq_nonneg (2*(f i * g i))]
    linarith only [sq_eq_zero_iff.mp q]
  · intro i
    have q : (2*(f i * g i))^2 = 0 := by
      linarith only [h i, sq_nonneg (A i - 1 + 2*g i^2), sq_nonneg (2*(f i * g i))]
    linarith only [sq_eq_zero_iff.mp q]

/-- Equality in the nonnegative obstruction forces the signed support. -/
theorem ternary (S : V → V → ℝ) (f g A : V → ℝ)
    (sf : ∀ i, sine S f i = -g i)
    (sfa : ∀ i, sine S (fun j => f j * A j) i = g i * A i)
    (Aform : ∀ i, A i = 1 - 2*g i^2)
    (disjoint : ∀ i, f i * g i = 0) :
    ∀ i, g i = 0 ∨ g i = 1 ∨ g i = -1 := by
  have e : (fun j => f j * A j) = f := by
    funext j
    rw [Aform]
    calc
      _ = f j - 2 * (f j * g j) * g j := by ring
      _ = f j := by rw [disjoint]; ring
  intro i
  have h := sfa i
  rw [e, sf, Aform] at h
  have q : g i * ((g i - 1)*(g i + 1)) = 0 := by linarith only [h]
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using q

/-- An entire trigonometric circle and the disjoint diagonal/off-diagonal
    supports follow label by label. The variables c,t are cosine and sine. -/
theorem circle (f g : ℝ) (tri : g = 0 ∨ g = 1 ∨ g = -1)
    (disjoint : f * g = 0) :
    (∀ c t : ℝ, c^2+t^2=1 → (1-2*g^2*t^2)^2+(2*g*c*t)^2=1) ∧
    ((1-g^2)^2+f^2) * (g^2+g)^2 = 0 ∧
    ((1-g^2)^2+f^2) * (g^2-g)^2 = 0 := by
  have cube : g^3 = g := by rcases tri with h|h|h <;> rw [h] <;> ring
  constructor
  · intro c t e
    calc
      _ = 1 + 4*(g^3-g)*g*t^4 + 4*g^2*t^2*(c^2+t^2-1) := by ring
      _ = 1 := by rw [cube, e]; ring
  rcases tri with h|h|h
  · rw [h]; constructor <;> ring
  · have hf : f = 0 := by rw [h] at disjoint; linarith only [disjoint]
    rw [h, hf]; constructor <;> ring
  · have hf : f = 0 := by rw [h] at disjoint; linarith only [disjoint]
    rw [h, hf]; constructor <;> ring

/-- Combined result from sine identities and frame contractions.
    The input p is the real part of H of the unspecified acceleration. -/
theorem jet (d : ℝ) (R : V ≃ V) (S : V → V → ℝ) (f g A p : V → ℝ)
    (card : (Fintype.card V : ℝ) = d^2)
    (skew : ∀ i j, S i j = -S j i)
    (traceA : (∑ i, A i) = -d)
    (normA : (∑ i, A i ^ 2) = d^2)
    (mass : (∑ i, (f i ^ 2 + g i ^ 2)) = d*(d+1))
    (bilin : (∑ i, ((f i + f (R i))^2 - (g i + g (R i))^2)) = 0)
    (linear : ∀ i, 2 * (f i + f (R i)) = 0)
    (ea : ∀ i, A (R i) = A i)
    (sf : ∀ i, sine S f i = -g i)
    (sfa : ∀ i, sine S (fun j => f j * A j) i = g i * A i)
    (sga : ∀ i, sine S (fun j => g j * A j) i = -(f i * A i))
    (za : (∑ i, A i * p i) = 0)
    (zr : (∑ i, (f i^2 + g i^2) * p i) = 0)
    (zp : (∑ i, p i) = 0)
    (correct : ∀ i, 2*(p i + p (R i)) + 2*(A i - 1 + 2*g i^2) = 0) :
    (∀ i, A i = 1 - 2*g i^2) ∧ (∀ i, f i * g i = 0) ∧
    (∀ i, g i = 0 ∨ g i = 1 ∨ g i = -1) ∧
    (∀ i, ∀ c t : ℝ, c^2+t^2=1 →
      (1-2*(g i)^2*t^2)^2+(2*(g i)*c*t)^2=1) := by
  obtain ⟨of', og⟩ := kernelOdd R f g bilin linear
  have er (i : V) : f (R i)^2 + g (R i)^2 = f i ^ 2 + g i ^ 2 := by
    rw [of', og]
    ring
  have z := normal R A (fun i => f i ^ 2 + g i ^ 2) p ea er za zr zp
  have o := cross S skew f g A sf sga
  obtain ⟨ae, fg⟩ := pointwise d A f g (fun i => 2 * (p i + p (R i)))
    card traceA normA mass o z correct
  have tr := ternary S f g A sf sfa ae fg
  exact ⟨ae, fg, tr, fun i => (circle (f i) (g i) (tr i) (fg i)).1⟩

end
end Audit09Jet

#print axioms Audit09Jet.kernelOdd
#print axioms Audit09Jet.normal
#print axioms Audit09Jet.cross
#print axioms Audit09Jet.obstruction
#print axioms Audit09Jet.pointwise
#print axioms Audit09Jet.ternary
#print axioms Audit09Jet.circle
#print axioms Audit09Jet.jet

end

-- Source Audit09Frame
section

/-!
Scalar Fourier and moment bridge for the second-order obstruction.
The normalized Fourier kernel is indexed by output first. All label sums
are unweighted. The physical variable is complex with ordinary conjugation.
-/

namespace Audit09
open Finset Complex Audit09Jet
open scoped ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [AddCommGroup V]

omit [AddCommGroup V] in
def dft (K : V → V → ℂ) (u : V → ℂ) (i : V) : ℂ :=
  ∑ j, K i j * u j

def sineK (K : V → V → ℂ) (i j : V) : ℝ := (K i j).im

structure Kernel (K : V → V → ℂ) : Prop where
  swap : ∀ i j, K i j = conj (K j i)
  neg : ∀ i j, K i (-j) = conj (K i j)

variable {K : V → V → ℂ}

omit [Fintype V] in
theorem Kernel.negFirst (h : Kernel K) (i j : V) :
    K (-i) j = conj (K i j) := by
  rw [h.swap (-i) j, h.neg, h.swap i j]

omit [Fintype V] in
theorem Kernel.skew (h : Kernel K) (i j : V) :
    sineK K i j = -sineK K j i := by
  unfold sineK
  rw [h.swap i j, conj_im]

theorem Kernel.evenReal (h : Kernel K) (r : V → ℝ)
    (er : ∀ i, r (-i) = r i) (i : V) :
    conj (dft K (fun j => r j) i) = dft K (fun j => r j) i ∧
    dft K (fun j => r j) (-i) = dft K (fun j => r j) i := by
  have v := Equiv.sum_comp (Equiv.neg V) (fun j => K i j * (r j : ℂ))
  simp only [Equiv.neg_apply, h.neg, er] at v
  constructor
  · unfold dft
    simp only [map_sum, map_mul, conj_ofReal]
    exact v
  · unfold dft
    simp only [h.negFirst]
    exact v

theorem Kernel.cosOdd (h : Kernel K) (r : V → ℝ)
    (od : ∀ i, r (-i) = -r i) (i : V) :
    (∑ j, (K i j).re * r j) = 0 := by
  have v := Equiv.sum_comp (Equiv.neg V) (fun j => (K i j).re * r j)
  simp only [Equiv.neg_apply, h.neg, od, conj_re, mul_neg, sum_neg_distrib] at v
  linarith only [v]

theorem Kernel.oddParts (k : Kernel K) (u : V → ℂ)
    (od : ∀ i, u (-i) = -u i) (i : V) :
    (dft K u i).re = -sine (sineK K) (fun j => (u j).im) i ∧
    (dft K u i).im = sine (sineK K) (fun j => (u j).re) i := by
  have r := k.cosOdd (fun j => (u j).re) (by intro j; simp only [od, neg_re]) i
  have t := k.cosOdd (fun j => (u j).im) (by intro j; simp only [od, neg_im]) i
  unfold dft sine sineK
  simp only [re_sum, im_sum, mul_re, mul_im, sum_sub_distrib,
    sum_add_distrib, r, t, zero_add, zero_sub, and_self]

def energy (u : V → ℂ) (i : V) : ℝ := (u i).re^2 + (u i).im^2

omit [Fintype V] [AddCommGroup V] in
theorem energy_sq (u : V → ℂ) (i : V) :
    (energy u i : ℂ) = u i * conj (u i) := by
  rw [mul_conj, normSq_apply]
  simp [energy, sq]

/-- These two bilinear identities come respectively from the second frame
    moment and the Parseval identity between the opposite mixed overlaps. -/
theorem odd_of_linear (u : V → ℂ)
    (sqsum : (∑ i, u i ^ 2) = 0)
    (revsum : (∑ i, u i * u (-i)) = 0)
    (linear : ∀ i, 2 * ((u i).re + (u (-i)).re) = 0) :
    ∀ i, u (-i) = -u i := by
  have sqneg := Equiv.sum_comp (Equiv.neg V) (fun i => u i ^ 2)
  simp only [Equiv.neg_apply, sqsum] at sqneg
  have all : (∑ i, (u i + u (-i))^2) = 0 := by
    have p (i : V) : (u i + u (-i))^2 = u i^2 + 2*(u i * u (-i)) + u (-i)^2 := by ring
    simp_rw [p, sum_add_distrib, ← mul_sum, sqsum, revsum, sqneg]
    ring
  have r := congrArg Complex.re all
  simp only [re_sum, sq, mul_re, add_re, add_im, zero_re] at r
  have p := kernelOdd (Equiv.neg V) (fun i => (u i).re) (fun i => (u i).im)
    (by simpa only [Equiv.neg_apply, sq] using r) linear
  intro i
  apply Complex.ext
  · exact (p.1 i).trans (neg_re _).symm
  · exact (p.2 i).trans (neg_im _).symm

variable [DecidableEq V]

/-- Normalized quantities H=m_xz/a and A=m_zz/a. The scalar identities
    are proved separately from the mixed-overlap and frame contractions. -/
structure Moments (d : ℝ) (K : V → V → ℂ) (H A : V → ℂ) : Prop where
  kernel : Kernel K
  card : (Fintype.card V : ℝ) = d^2
  atZero : H 0 = 0
  sqsum : (∑ i, H i ^ 2) = 0
  revsum : (∑ i, H i * H (-i)) = 0
  mass : (∑ i, H i * conj (H i)) = (d:ℂ)*(d+1)
  traceA : (∑ i, A i) = -(d:ℂ)
  normA : (∑ i, A i * conj (A i)) = (d:ℂ)^2
  Fh : ∀ i, dft K H i = H (-i)
  Fr : ∀ i, dft K (fun j => (energy H j : ℂ)) i = conj (A i) + if i=0 then (d:ℂ) else 0
  FhA : ∀ i, dft K (fun j => H j * conj (A j)) i = H i * conj (A i)
  linear : ∀ i, 2 * ((H i).re + (H (-i)).re) = 0

def test (H A : V → ℂ) (i : V) : ℝ := (A i).re + energy H i - 1
def residual (H A : V → ℂ) (i : V) : ℝ := 2*((A i).re - 1 + 2*(H i).im^2)

structure Support (H A : V → ℂ) : Prop where
  odd : ∀ i, H (-i) = -H i
  atZero : H 0 = 0
  diag : ∀ i, A i = ↑(1 - 2*(H i).im^2 : ℝ)
  disjoint : ∀ i, (H i).re * (H i).im = 0
  tri : ∀ i, (H i).im = 0 ∨ (H i).im = 1 ∨ (H i).im = -1

variable {d : ℝ} {H A : V → ℂ}

theorem Moments.odd (h : Moments d K H A) : ∀ i, H (-i) = -H i :=
  odd_of_linear H h.sqsum h.revsum h.linear

theorem Moments.even (h : Moments d K H A) (i : V) :
    energy H (-i) = energy H i := by
  simp [energy, h.odd]

theorem Moments.realEven (h : Moments d K H A) (i : V) :
    conj (A i) = A i ∧ A (-i) = A i := by
  obtain ⟨r, e⟩ := h.kernel.evenReal (energy H) h.even i
  simp only [h.Fr, map_add, starRingEnd_self_apply, apply_ite (conj : ℂ → ℂ),
    conj_ofReal, map_zero, neg_eq_zero] at r e
  constructor
  · exact (add_right_cancel r).symm
  · simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) (add_right_cancel e)

theorem Moments.sines (h : Moments d K H A) :
    (∀ i, sine (sineK K) (fun i => (H i).re) i = -(H i).im) ∧
    (∀ i, sine (sineK K) (fun j => (H j).re * (A j).re) i = (H i).im * (A i).re) ∧
    (∀ i, sine (sineK K) (fun j => (H j).im * (A j).re) i = -((H i).re * (A i).re)) := by
  have ae (j : V) := (h.realEven j).2
  have ac (j : V) := (h.realEven j).1
  have ai (j : V) := conj_eq_iff_im.mp (ac j)
  have st (i : V) := h.kernel.oddParts (fun j => H j * conj (A j))
    (by intro j; simp only [h.odd, ae, neg_mul]) i
  have pp (i : V) := st i
  simp only [h.FhA] at pp
  simp only [ac, mul_re, mul_im, ai, mul_zero, sub_zero, zero_add] at pp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have q := (h.kernel.oddParts H h.odd i).2
    rw [h.Fh, h.odd, neg_im] at q
    exact q.symm
  · exact fun i => (pp i).2.symm
  · intro i
    linarith only [(pp i).1]

theorem Moments.reals (h : Moments d K H A) :
    (∑ i, (A i).re) = -d ∧
    (∑ i, (A i).re ^ 2) = d^2 ∧
    (∑ i, ((H i).re^2 + (H i).im^2)) = d*(d+1) := by
  refine ⟨?_, ?_, ?_⟩
  · have q := congrArg Complex.re h.traceA
    simpa only [re_sum, neg_re, ofReal_re] using q
  · apply ofReal_injective
    have ar (j : V) := conj_eq_iff_re.mp (h.realEven j).1
    have ac (j : V) := (h.realEven j).1
    simp only [ofReal_sum, ofReal_mul, ar, sq]
    simpa only [ac, sq] using h.normA
  · apply ofReal_injective
    change ((∑ i, energy H i : ℝ) : ℂ) = _
    simp only [ofReal_sum, energy_sq, ofReal_mul, ofReal_add, ofReal_one]
    exact h.mass

/-- No acceleration is needed if the single pairing has already been
    obtained, for instance by a limit of normalized differences. -/
theorem Moments.support (h : Moments d K H A)
    (testZero : (∑ i, test H A i * residual H A i) = 0) : Support H A := by
  obtain ⟨ta, na, mass⟩ := h.reals
  obtain ⟨sf, sfa, sga⟩ := h.sines
  have x := cross (sineK K) h.kernel.skew (fun i => (H i).re) (fun i => (H i).im)
    (fun i => (A i).re) sf sga
  have o := obstruction d (fun i => (A i).re) (fun i => (H i).re) (fun i => (H i).im)
    (fun _ => 0) h.card ta na mass x (by simp)
  simp only [zero_add] at o
  have z := o.symm.trans testZero
  have pair (i : V) := (sum_eq_zero_iff_of_nonneg
      (fun j _ => add_nonneg (sq_nonneg ((A j).re - 1 + 2*(H j).im^2))
        (sq_nonneg (2*((H j).re * (H j).im))))).mp z i (mem_univ i)
  have ae (i : V) : (A i).re = 1 - 2*(H i).im^2 := by
    have q : ((A i).re - 1 + 2*(H i).im^2)^2 = 0 := by
      linarith only [pair i, sq_nonneg ((A i).re - 1 + 2*(H i).im^2),
        sq_nonneg (2*((H i).re * (H i).im))]
    linarith only [sq_eq_zero_iff.mp q]
  have fg (i : V) : (H i).re * (H i).im = 0 := by
    have q : (2*((H i).re * (H i).im))^2 = 0 := by
      linarith only [pair i, sq_nonneg ((A i).re - 1 + 2*(H i).im^2),
        sq_nonneg (2*((H i).re * (H i).im))]
    linarith only [sq_eq_zero_iff.mp q]
  have t := ternary (sineK K) (fun i => (H i).re) (fun i => (H i).im)
    (fun i => (A i).re) sf sfa ae fg
  refine ⟨h.odd, h.atZero, ?_, fg, t⟩
  intro i
  rw [← ae]
  exact (conj_eq_iff_re.mp (h.realEven i).1).symm

/-- The three mixed identities for a chart direction U imply annihilation
    of that Jacobian vector by the real test functional. -/
theorem Moments.kill (h : Moments d K H A) (U : V → ℂ)
    (p0 : (∑ i, U i) = 0)
    (pa : (∑ i, U i * conj (A i)) = 0)
    (pr : (∑ i, (energy H i : ℂ) * U i) = 0) :
    (∑ i, test H A i * (2*((U i).re + (U (-i)).re))) = 0 := by
  have ai (j : V) := conj_eq_iff_im.mp (h.realEven j).1
  have a : (∑ i, (A i).re * (U i).re) = 0 := by
    simpa only [re_sum, mul_re, conj_re, conj_im, ai, neg_zero, mul_zero,
      sub_zero, zero_re, mul_comm (U _).re] using congrArg Complex.re pa
  have b : (∑ i, energy H i * (U i).re) = 0 := by
    simpa only [re_sum, re_ofReal_mul, zero_re] using congrArg Complex.re pr
  have c : (∑ i, (U i).re) = 0 := by
    simpa only [re_sum, zero_re] using congrArg Complex.re p0
  exact normal (Equiv.neg V) (fun i => (A i).re) (energy H) (fun i => (U i).re)
    (fun i => congrArg Complex.re (h.realEven i).2) h.even a b c

theorem Moments.corrected (h : Moments d K H A) (U : V → ℂ)
    (p0 : (∑ i, U i) = 0)
    (pa : (∑ i, U i * conj (A i)) = 0)
    (pr : (∑ i, (energy H i : ℂ) * U i) = 0)
    (correct : ∀ i, 2*((U i).re + (U (-i)).re) + residual H A i = 0) :
    Support H A := by
  apply h.support
  have z := h.kill U p0 pa pr
  have eq (i : V) := eq_neg_of_add_eq_zero_right (correct i)
  simp_rw [eq, mul_neg, sum_neg_distrib, z, neg_zero]

end
end Audit09

#print axioms Audit09.odd_of_linear
#print axioms Audit09.Moments.realEven
#print axioms Audit09.Moments.sines
#print axioms Audit09.Moments.support
#print axioms Audit09.Moments.kill
#print axioms Audit09.Moments.corrected

end

-- Source Audit09Raw
section

/-! Derivation of normalized jet moments from the displacement coefficients.
The inputs record exactly the four overlaps a=m_xx, b=m_xz, c=m_zx, e=m_zz.
No ratio vanishing or normalization at the zero label is implicit. -/

namespace Audit09
open Finset Complex
open scoped ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]

def delta (d : ℝ) (i : V) : ℂ := if i = 0 then (d:ℂ) else 0

def mixed (d : ℝ) (a b : V → ℂ) (i : V) : ℂ := ((d:ℂ)+1)*(b i * conj (a i))

def diagonal (d : ℝ) (a e : V → ℂ) (i : V) : ℂ := mixed d a e i - delta d i

structure Raw (d : ℝ) (K : V → V → ℂ) (a b c e : V → ℂ) : Prop where
  kernel : Kernel K
  card : (Fintype.card V : ℝ) = d^2
  a0 : a 0 = 1
  b0 : b 0 = 0
  c0 : c 0 = 0
  e0 : e 0 = 1
  sic : ∀ i, ((d:ℂ)+1) * (a i * conj (a i)) = 1 + delta d i
  rev : ∀ i, b (-i) * conj (a (-i)) = a i * conj (c i)
  sq : (∑ i, (b i * conj (a i))^2) = 0
  bc : (∑ i, b i * conj (c i)) = 0
  bb : (∑ i, b i * conj (b i)) = (d:ℂ)
  ea : (∑ i, e i * conj (a i)) = 0
  ee : (∑ i, e i * conj (e i)) = (d:ℂ)
  Fba : ∀ i, dft K (fun j => b j * conj (a j)) i = a i * conj (c i)
  Fbb : ∀ i, dft K (fun j => b j * conj (b j)) i = a i * conj (e i)
  Fbe : ∀ i, dft K (fun j => b j * conj (e j)) i = b i * conj (e i)

/-- The four contractions with an arbitrary horizontal acceleration.
The second frame moment is used only in the last one. -/
structure Direction (a b e p q : V → ℂ) : Prop where
  p0 : p 0 = 0
  rev : ∀ i, p (-i) * conj (a (-i)) = a i * conj (q i)
  pa : (∑ i, p i * conj (a i)) = 0
  pe : (∑ i, p i * conj (e i)) = 0
  fr : (∑ i, (b i * conj (b i)) * (p i * conj (a i))) = 0

variable {K : V → V → ℂ} {d : ℝ} {a b c e : V → ℂ}

omit [AddCommGroup V] [DecidableEq V] in
theorem dft_const_mul (s : ℂ) (K : V → V → ℂ) (u : V → ℂ) (i : V) :
    dft K (fun j => s * u j) i = s * dft K u i := by
  unfold dft
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [AddCommGroup V] [DecidableEq V] in
theorem dft_sub (K : V → V → ℂ) (u v : V → ℂ) (i : V) :
    dft K (fun j => u j - v j) i = dft K u i - dft K v i := by
  unfold dft
  simp_rw [mul_sub, sum_sub_distrib]

theorem sum_delta (d : ℝ) : (∑ i : V, delta d i) = (d:ℂ) := by
  simp [delta]

theorem Raw.unit (h : Raw d K a b c e) {i : V} (hi : i ≠ 0) :
    ((d:ℂ)+1) * (a i * conj (a i)) = 1 := by
  simpa only [delta, if_neg hi, add_zero] using h.sic i

theorem Raw.mixedMul (h : Raw d K a b c e) (u v : V → ℂ)
    (hu : u 0 = 0) (i : V) :
    mixed d a u i * conj (mixed d a v i) = ((d:ℂ)+1) * (u i * conj (v i)) := by
  by_cases hi : i = 0
  · simp [mixed, hi, hu]
  simp only [mixed, map_mul, map_add, conj_ofReal, map_one, starRingEnd_self_apply]
  calc
    _ = (((d:ℂ)+1) * (a i * conj (a i))) * (((d:ℂ)+1)*(u i * conj (v i))) := by ring
    _ = _ := by rw [h.unit hi, one_mul]

theorem Raw.mixedDiag (h : Raw d K a b c e) (u : V → ℂ) (hu : u 0 = 0) (i : V) :
    mixed d a u i * conj (diagonal d a e i) = ((d:ℂ)+1) * (u i * conj (e i)) := by
  by_cases hi : i = 0
  · simp [mixed, hi, hu]
  simpa only [diagonal, delta, if_neg hi, sub_zero] using h.mixedMul u e hu i

theorem Raw.energy (h : Raw d K a b c e) (i : V) :
    (Audit09.energy (mixed d a b) i : ℂ) = ((d:ℂ)+1) * (b i * conj (b i)) := by
  rw [energy_sq, h.mixedMul b b h.b0]

theorem Raw.diagSq (h : Raw d K a b c e) (i : V) :
    diagonal d a e i * conj (diagonal d a e i)
      = ((d:ℂ)+1) * (e i * conj (e i)) - delta d i := by
  by_cases hi : i = 0
  · simp [diagonal, mixed, hi, h.a0, h.e0, delta]
  simp only [diagonal, delta, if_neg hi, sub_zero, mixed, map_mul, map_add, conj_ofReal,
    map_one, starRingEnd_self_apply]
  calc
    _ = (((d:ℂ)+1) * (a i * conj (a i))) * (((d:ℂ)+1)*(e i * conj (e i))) := by ring
    _ = _ := by rw [h.unit hi, one_mul]

theorem Raw.revProd (h : Raw d K a b c e) (i : V) :
    mixed d a b i * mixed d a b (-i) = ((d:ℂ)+1) * (b i * conj (c i)) := by
  by_cases hi : i = 0
  · simp [mixed, hi, h.b0]
  simp only [mixed, h.rev]
  calc
    _ = (((d:ℂ)+1) * (a i * conj (a i))) * (((d:ℂ)+1)*(b i * conj (c i))) := by ring
    _ = _ := by rw [h.unit hi, one_mul]

omit [Fintype V] [DecidableEq V] in
theorem mixedRev {p q : V → ℂ} (d : ℝ) (a : V → ℂ)
    (rev : ∀ i, p (-i) * conj (a (-i)) = a i * conj (q i)) (i : V) :
    mixed d a q i = conj (mixed d a p (-i)) := by
  simp only [mixed, rev, map_mul, map_add, conj_ofReal, map_one, starRingEnd_self_apply]
  ring

omit [Fintype V] [DecidableEq V] in
theorem realMixedSum {p q : V → ℂ} (d : ℝ) (a : V → ℂ)
    (rev : ∀ i, p (-i) * conj (a (-i)) = a i * conj (q i)) (i : V) :
    (mixed d a p i).re + (mixed d a p (-i)).re =
      (d+1) * (((p i + q i) * conj (a i)).re) := by
  have v := congrArg Complex.re (mixedRev d a rev i)
  rw [conj_re] at v
  rw [← v, ← add_re]
  unfold mixed
  rw [← mul_add, ← add_mul, ← ofReal_one, ← ofReal_add, re_ofReal_mul]

def linearCoeff (a b c : V → ℂ) (i : V) : ℝ := 2 * (((b i + c i) * conj (a i)).re)

def quadCoeff (a b c e : V → ℂ) (i : V) : ℝ :=
  normSq (b i + c i) + 2 * (((e i - a i) * conj (a i)).re)

theorem Raw.moments (h : Raw d K a b c e) (l : ∀ i, linearCoeff a b c i = 0) :
    Moments d K (mixed d a b) (diagonal d a e) := by
  refine ⟨h.kernel, h.card, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mixed, h.b0]
  · simp_rw [mixed, mul_pow ((d:ℂ)+1), ← mul_sum, h.sq, mul_zero]
  · simp_rw [h.revProd, ← mul_sum, h.bc, mul_zero]
  · simp_rw [h.mixedMul b b h.b0, ← mul_sum, h.bb]
    ring
  · unfold diagonal mixed
    rw [sum_sub_distrib, ← mul_sum, h.ea, sum_delta]
    ring
  · simp_rw [h.diagSq, sum_sub_distrib, ← mul_sum, h.ee, sum_delta]
    ring
  · intro i
    unfold mixed
    rw [dft_const_mul, h.Fba, h.rev]
  · intro i
    simp_rw [h.energy, dft_const_mul, h.Fbb, diagonal, mixed, map_sub, map_mul, map_add,
      map_one, conj_ofReal, starRingEnd_self_apply, delta, apply_ite (conj : ℂ → ℂ), map_zero, conj_ofReal]
    ring
  · intro i
    simp_rw [h.mixedDiag b h.b0, dft_const_mul, h.Fbe]
  · intro i
    rw [realMixedSum d a h.rev]
    unfold linearCoeff at l
    rw [mul_left_comm (2:ℝ), l, mul_zero]

theorem Raw.directions (h : Raw d K a b c e) {p q : V → ℂ}
    (j : Direction a b e p q) :
    ((∑ i, mixed d a p i) = 0) ∧
    ((∑ i, mixed d a p i * conj (diagonal d a e i)) = 0) ∧
    ((∑ i, (Audit09.energy (mixed d a b) i : ℂ) * mixed d a p i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [mixed, ← mul_sum, j.pa, mul_zero]
  · simp_rw [h.mixedDiag p j.p0, ← mul_sum, j.pe, mul_zero]
  · have eq (i : V) : (Audit09.energy (mixed d a b) i : ℂ) * mixed d a p i =
        ((d:ℂ)+1)^2 * ((b i * conj (b i)) * (p i * conj (a i))) := by
      rw [h.energy]
      unfold mixed
      ring
    simp_rw [eq, ← mul_sum, j.fr, mul_zero]

theorem Raw.annihilate (h : Raw d K a b c e) (l : ∀ i, linearCoeff a b c i = 0)
    {p q : V → ℂ} (j : Direction a b e p q) :
    (∑ i, test (mixed d a b) (diagonal d a e) i * ((d+1)*linearCoeff a p q i)) = 0 := by
  obtain ⟨p0, pa, pr⟩ := h.directions j
  have v := (h.moments l).kill (mixed d a p) p0 pa pr
  simp_rw [realMixedSum d a j.rev, mul_left_comm (2:ℝ) (d+1)] at v
  exact v

theorem Raw.quadratic (h : Raw d K a b c e) (l : ∀ i, linearCoeff a b c i = 0) (i : V) :
    (d+1) * quadCoeff a b c e i = residual (mixed d a b) (diagonal d a e) i := by
  have t := (h.moments l).odd i
  have h0 : (fun j => b j + c j) 0 = 0 := by simp [h.b0, h.c0]
  have add : mixed d a (fun j => b j + c j) i = mixed d a b i + mixed d a c i := by
    unfold mixed
    ring
  have n : (d+1) * normSq (b i + c i) = 4*(mixed d a b i).im^2 := by
    have eq := h.mixedMul (fun j => b j + c j) (fun j => b j + c j) h0 i
    rw [add, mixedRev d a h.rev, t, mul_conj, mul_conj,
      ← ofReal_one, ← ofReal_add, ← ofReal_mul, ofReal_inj] at eq
    rw [← eq, normSq_apply]
    simp only [map_neg, add_re, add_im, neg_re, neg_im, conj_re, conj_im]
    ring
  have u : (d+1) * (((e i - a i) * conj (a i)).re) =
      (diagonal d a e i).re - 1 := by
    have t : (((d:ℂ)+1) * ((e i - a i) * conj (a i))) = diagonal d a e i - 1 := by
      rw [sub_mul, mul_sub, h.sic]
      unfold diagonal mixed
      ring
    rw [← ofReal_one, ← ofReal_add] at t
    simpa only [re_ofReal_mul, sub_re, one_re] using congrArg Complex.re t
  unfold quadCoeff residual
  rw [mul_add, n, mul_left_comm (d+1) 2, u]
  ring

/-- A raw second-order zero with an unrestricted chart correction. -/
theorem Raw.corrected (h : Raw d K a b c e) (l : ∀ i, linearCoeff a b c i = 0)
    {p q : V → ℂ} (j : Direction a b e p q)
    (corr : ∀ i, linearCoeff a p q i + quadCoeff a b c e i = 0) :
    Support (mixed d a b) (diagonal d a e) := by
  apply (h.moments l).support
  have eq (i : V) : residual (mixed d a b) (diagonal d a e) i =
      -((d+1) * linearCoeff a p q i) := by
    rw [← h.quadratic l, eq_neg_of_add_eq_zero_right (corr i), mul_neg]
  simp_rw [eq, mul_neg, sum_neg_distrib, h.annihilate l j, neg_zero]

theorem Raw.factor (h : Raw d K a b c e) (u : V → ℂ)
    (hu : u 0 = 0) (i : V) : u i = a i * mixed d a u i := by
  by_cases hi : i = 0
  · simp [mixed, hi, hu]
  calc
    _ = (((d:ℂ)+1) * (a i * conj (a i))) * u i := by rw [h.unit hi, one_mul]
    _ = _ := by unfold mixed; ring

theorem Raw.factorE (h : Raw d K a b c e) (i : V) : e i = a i * diagonal d a e i := by
  by_cases hi : i = 0
  · simp [hi, h.a0, h.e0, diagonal, mixed, delta]
  calc
    _ = (((d:ℂ)+1) * (a i * conj (a i))) * e i := by rw [h.unit hi, one_mul]
    _ = _ := by simp only [diagonal, delta, if_neg hi, sub_zero, mixed]; ring

/-- Two-vector compressed overlaps, expressed without choosing square roots. -/
theorem Raw.compression (h : Raw d K a b c e)
    (s : Support (mixed d a b) (diagonal d a e)) (i : V) :
    let f : ℂ := (mixed d a b i).re
    let g : ℂ := (mixed d a b i).im
    (a i + e i + I*(b i - c i))/2 = a i * (1-g^2+I*f) ∧
    (a i + e i - I*(b i - c i))/2 = a i * (1-g^2-I*f) ∧
    (a i - e i - I*(b i + c i))/2 = a i * (g^2+g) ∧
    (a i - e i + I*(b i + c i))/2 = a i * (g^2-g) := by
  dsimp only
  have eb := h.factor b h.b0 i
  have ec := h.factor c h.c0 i
  have ee := h.factorE i
  rw [mixedRev d a h.rev, s.odd] at ec
  rw [s.diag] at ee
  rw [← re_add_im (mixed d a b i)] at eb ec
  rw [eb, ec, ee]
  simp only [map_neg, map_add, map_mul, conj_ofReal, conj_I, ofReal_sub, ofReal_one,
      ofReal_mul, ofReal_pow, ofReal_ofNat]
  have hi : I^2 = -1 := I_sq
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring_nf <;> simp only [hi] <;> ring

end
end Audit09

#print axioms Audit09.Raw.moments
#print axioms Audit09.Raw.annihilate
#print axioms Audit09.Raw.quadratic
#print axioms Audit09.Raw.corrected
#print axioms Audit09.Raw.compression

end

-- Source Audit09Harmonic
section

/-! Character convolution, signed support and the integral numerator.
The normalized kernel is indexed by output first. No divisibility by two
of an unknown fiducial entry is required. -/

namespace Audit09
open Finset Complex
open scoped ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [AddCommGroup V] [DecidableEq V]

structure Fourier (d : ℝ) (K : V → V → ℂ) : Prop extends Kernel K where
  atZero : ∀ i, (d:ℂ) * K i 0 = 1
  sub : ∀ i j t, K (i-t) j = ((d:ℂ) * K i j) * K j t
  orth : ∀ i j, (∑ t, K i t * K t j) = if i = j then 1 else 0

def C (d : ℝ) (i : V) : ℂ := 1 + delta d i
def conv (u v : V → ℂ) (i : V) : ℂ := ∑ t, u t * v (i-t)
def f (h : V → ℂ) (i : V) : ℂ := (h i).re
def g (h : V → ℂ) (i : V) : ℂ := (h i).im
def s (h : V → ℂ) (i : V) : ℂ := (g h i)^2

variable {d : ℝ} {K : V → V → ℂ} {H A : V → ℂ}

theorem Fourier.inv (h : Fourier d K) (u : V → ℂ) (i : V) :
    dft K (dft K u) i = u i := by
  unfold dft
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h.orth]
  simp [ite_mul]

theorem Fourier.dftDelta (h : Fourier d K) :
    dft K (delta d) = fun _ => 1 := by
  funext i
  simp only [dft, delta, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [mul_comm, h.atZero]

theorem Fourier.dftC (h : Fourier d K) (i : V) : dft K (C d) i = C d i := by
  have one : dft K (fun _ => 1) i = delta d i := by
    rw [← h.dftDelta, h.inv]
  have sum (u v : V → ℂ) : dft K (fun j => u j + v j) i = dft K u i + dft K v i := by
    unfold dft
    simp_rw [mul_add, sum_add_distrib]
  unfold C
  rw [sum (fun _ => 1) (delta d), one, h.dftDelta]
  ring

theorem Fourier.product (h : Fourier d K) (u v : V → ℂ) (i : V) :
    conv (dft K u) (dft K v) i = (d:ℂ) * dft K (fun j => u j * v j) i := by
  have p (t j : V) :
      dft K u t * (K (i-t) j * v j) =
       ((d:ℂ) * K i j * v j) * (K j t * dft K u t) := by
    rw [h.sub]
    ring
  change (∑ t, dft K u t * (∑ j, K (i-t) j * v j)) =
      (d:ℂ) * (∑ j, K i j * (u j * v j))
  simp_rw [mul_sum, p]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  change ((d:ℂ)*K i j*v j) * dft K (dft K u) j = _
  rw [h.inv]
  ring

omit [DecidableEq V] in
theorem dft_real_on_odd (k : Kernel K) (H : V → ℂ) (od : ∀ i, H (-i) = -H i)
    (eig : ∀ i, dft K H i = H (-i)) :
    dft K (f H) = fun i => -I * g H i := by
  funext i
  have p := k.oddParts (f H) (by intro j; simp [f, od]) i
  have q := (k.oddParts H od i).2
  rw [eig, od, neg_im] at q
  apply Complex.ext
  · rw [p.1]
    simp [f, g, Audit09Jet.sine]
  · rw [p.2]
    simpa [f, g] using q.symm

theorem Moments.energyFourier (m : Moments d K H A) (z : Support H A) (i : V) :
    dft K (fun j => (energy H j : ℂ)) i = C d i - 2*s H i := by
  rw [m.Fr, z.diag, conj_ofReal]
  simp only [C, delta, s, g, ofReal_sub, ofReal_mul, ofReal_pow, ofReal_one,
      ofReal_ofNat]
  ring

theorem Moments.energyInv (m : Moments d K H A) (z : Support H A)
    (k : Fourier d K) (i : V) :
    (energy H i : ℂ) = C d i - 2*dft K (s H) i := by
  have q := k.inv (fun j => (energy H j : ℂ)) i
  rw [show dft K (fun j => (energy H j : ℂ)) = (fun j => C d j - 2*s H j)
        from funext (m.energyFourier z), dft_sub, dft_const_mul, k.dftC] at q
  exact q.symm

theorem Moments.convEq (m : Moments d K H A) (z : Support H A)
    (k : Fourier d K) (i : V) :
    conv (g H) (g H) i = (d:ℂ) * (dft K (s H) i - C d i + 2*s H i) := by
  have p := k.product (f H) (f H) i
  have l : conv (dft K (f H)) (dft K (f H)) i = -conv (g H) (g H) i := by
    rw [dft_real_on_odd k.toKernel H z.odd m.Fh]
    unfold conv
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    calc
      _ = I^2 * (g H t * g H (i-t)) := by ring
      _ = _ := by rw [I_sq]; ring
  have r : (fun j => f H j * f H j) = (fun j => (energy H j : ℂ) - s H j) := by
    funext j
    simp only [f, s, g, energy, ofReal_add, ofReal_pow]
    ring
  rw [l, r, dft_sub, m.energyFourier z] at p
  rw [← neg_neg (conv _ _ _), p]
  ring

omit [Fintype V] [DecidableEq V] in
theorem Support.binary (z : Support H A) (i : V) :
    s H i = 0 ∨ s H i = 1 := by
  rcases z.tri i with h|h|h <;> simp [s, g, h]

omit [Fintype V] [DecidableEq V] in
theorem Support.on (z : Support H A) {i : V} (nz : g H i ≠ 0) :
    i ≠ 0 ∧ s H i = 1 ∧ energy H i = 1 := by
  have iz : i ≠ 0 := by
    rintro rfl
    simp [g, z.atZero] at nz
  have nzi : (H i).im ≠ 0 := by simpa [g] using nz
  have fz := (mul_eq_zero.mp (z.disjoint i)).resolve_right nzi
  have ss := (z.binary i).resolve_left (pow_ne_zero 2 nz)
  refine ⟨iz, ss, ?_⟩
  apply ofReal_injective
  simp only [energy, fz, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, ofReal_pow, ofReal_one]
  exact ss

theorem Moments.convOn (m : Moments d K H A) (z : Support H A)
    (k : Fourier d K) (i : V) (nz : g H i ≠ 0) :
    conv (g H) (g H) i = (d:ℂ) := by
  obtain ⟨iz, ss, rr⟩ := z.on nz
  have ci : C d i = 1 := by simp [C, delta, iz]
  have e := m.energyInv z k i
  rw [rr, ofReal_one, ci] at e
  have zf : dft K (s H) i = 0 := by
    have q : 2 * dft K (s H) i = 0 := by
      exact sub_eq_self.mp e.symm
    exact (mul_eq_zero.mp q).resolve_left (by norm_num)
  rw [m.convEq z k, ci, zf, ss]
  ring

omit [Fintype V] [DecidableEq V] in
/-- Squared modulus of the new diagonal alone. -/
theorem Support.localModulus (z : Support H A) (i : V) :
    let b := 1 - s H i + I*f H i
    b * conj b = 1 - 2*s H i + (energy H i : ℂ) := by
  dsimp only
  have se : s H i ^ 2 = s H i := by
    rcases z.binary i with a|a <;> rw [a] <;> ring
  have cs : conj (s H i) = s H i := by simp [s, g]
  have cf : conj (f H i) = f H i := by simp [f]
  have e : (energy H i : ℂ) = f H i ^ 2 + s H i := by
    simp [energy, f, s, g]
  simp only [map_add, map_sub, map_mul, map_one, cs, cf, conj_I, e]
  calc
    _ = 1 - 2*s H i + s H i ^ 2 - I^2*f H i ^ 2 := by ring
    _ = _ := by rw [se, I_sq]; ring

/-- Eliminate both Fourier transforms from the twirl coefficient. -/
theorem Moments.localNumerator (m : Moments d K H A) (z : Support H A)
    (k : Fourier d K) (i : V) :
    let b := 1 - s H i + I*f H i
    (d:ℂ)*C d i * (b * conj b) = 2*((d:ℂ)*s H i - conv (g H) (g H) i) := by
  dsimp only
  have zc : C d i * (1 - 2*s H i + (energy H i : ℂ)) =
      C d i - 2*s H i + (energy H i : ℂ) := by
    by_cases hi : i = 0
    · simp [hi, s, g, energy, z.atZero]
    · simp [C, delta, hi]
  have lm := z.localModulus i
  dsimp only at lm
  rw [lm, mul_assoc (d:ℂ), zc, m.energyInv z k, m.convEq z k]
  ring

def uu (a b c e : V → ℂ) (i : V) : ℂ :=
  (a i + e i + I*(b i - c i))/2

theorem Raw.numerator {a b c e : V → ℂ} (h : Raw d K a b c e)
    (l : ∀ i, linearCoeff a b c i = 0)
    (z : Support (mixed d a b) (diagonal d a e)) (k : Fourier d K) (i : V) :
    (d:ℂ) * (d+1) * (uu a b c e i * conj (uu a b c e i)) =
      2*((d:ℂ) * s (mixed d a b) i - conv (g (mixed d a b)) (g (mixed d a b)) i) := by
  let t := 1 - s (mixed d a b) i + I * f (mixed d a b) i
  have p : uu a b c e i = a i * t := (h.compression z i).1
  have ci : ((d:ℂ)+1)*(a i * conj (a i)) = C d i := h.sic i
  rw [p, map_mul]
  calc
    _ = (d:ℂ)*(((d:ℂ)+1)*(a i * conj (a i))) * (t * conj t) := by ring
    _ = _ := by rw [ci]; exact (h.moments l).localNumerator z k i

omit [Fintype V] [DecidableEq V] in
theorem Support.integers (z : Support H A) :
    ∃ r : V → ℤ, (∀ i, (r i : ℂ) = g H i) ∧ (∀ i, r i ≠ 0 → r i ^ 2 = 1) := by
  have t (i : V) : ∃ n : ℤ, (n : ℂ) = g H i ∧ (n ≠ 0 → n^2 = 1) := by
    rcases z.tri i with h | h | h
    · exact ⟨0, by simp [g, h]⟩
    · exact ⟨1, by simp [g, h]⟩
    · exact ⟨-1, by simp [g, h]⟩
  choose r hr using t
  exact ⟨r, fun i => (hr i).1, fun i => (hr i).2⟩

end
end Audit09

#print axioms Audit09.Fourier.inv
#print axioms Audit09.Fourier.product
#print axioms Audit09.Moments.convOn
#print axioms Audit09.Raw.numerator
#print axioms Audit09.Support.integers

end

-- Source WH10Phase
section

/-! The exact cyclic complex character, symplectic Fourier involution,
and invertibility of doubling in every odd dimension. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate Real
noncomputable section

abbrev Label (d : ℕ) := ZMod d × ZMod d
abbrev Vec (d : ℕ) := ZMod d → ℂ

variable {d : ℕ} [NeZero d]

theorem dc (d : ℕ) [NeZero d] : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
theorem dr (d : ℕ) [NeZero d] : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)

def root (d : ℕ) := exp (↑(2 * π / d : ℝ) * I)

theorem primitive (d : ℕ) [NeZero d] : IsPrimitiveRoot (root d) d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have ex (n : ℕ) : root d ^ n = exp (↑(2 * π * n / d : ℝ) * I) := by
    unfold root
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  refine IsPrimitiveRoot.mk_of_lt _ (NeZero.pos d) ?_ ?_
  · rw [ex, mul_div_cancel_right₀ _ (dr d)]
    push_cast
    exact exp_two_pi_mul_I
  · intro l hl lt eq
    rw [ex] at eq
    have q := congrArg Complex.re eq
    rw [exp_ofReal_mul_I_re, one_re] at q
    have ll : (l:ℝ) < d := by exact_mod_cast lt
    have hp : (0:ℝ) < 2 * π * l / d := by positivity
    have up : 2 * π * l / d < 2 * π :=
      (div_lt_iff₀ hd).mpr (mul_lt_mul_of_pos_left ll (by positivity))
    exact hp.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (lt_trans (by linarith [Real.pi_pos]) hp) up).mp q)

def χ (a : ZMod d) := root d ^ a.val

omit [NeZero d] in
theorem χzero : χ (0 : ZMod d) = 1 := by simp [χ]
omit [NeZero d] in
theorem χne (i : ZMod d) : χ i ≠ 0 := by
  exact pow_ne_zero _ (exp_ne_zero _)

theorem mod_pow (n : ℕ) : root d ^ (n % d) = root d ^ n := by
  conv =>
    rhs
    rw [← Nat.mod_add_div n d, pow_add, pow_mul,
      (primitive d).pow_eq_one, one_pow, mul_one]

theorem χone : χ (1 : ZMod d) = root d := by
  rw [χ, ZMod.val_one_eq_one_mod, mod_pow, pow_one]

theorem χadd (i j : ZMod d) : χ (i+j) = χ i * χ j := by
  unfold χ
  rw [← pow_add, ZMod.val_add, mod_pow]

theorem χconj (i : ZMod d) : conj (χ i) = χ (-i) := by
  have ec : root d * conj (root d) = 1 := by
    unfold root
    rw [← exp_conj, ← exp_add, map_mul, conj_ofReal, conj_I, mul_neg,
      add_neg_cancel, exp_zero]
  apply mul_left_cancel₀ (χne i)
  rw [← χadd, add_neg_cancel, χzero, χ, map_pow, ← mul_pow, ec, one_pow]

theorem χorth (k : ZMod d) :
    (∑ j, χ (j*k)) = if k = 0 then (d:ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk, χzero, ZMod.card]
  rw [if_neg hk]
  have ne : χ k ≠ 1 :=
    (primitive d).pow_ne_one_of_pos_of_lt (by simpa using hk) k.val_lt
  have e : χ k * (∑ j, χ (j*k)) = (∑ j, χ (j*k)) := by
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft 1)
    intro j
    rw [Equiv.coe_addLeft, add_mul, one_mul, χadd]
  exact (mul_eq_zero.mp (show (χ k - 1) * (∑ j, χ (j*k)) = 0 by
    rw [sub_mul, one_mul, sub_eq_zero.mpr e])).resolve_left (sub_ne_zero.mpr ne)

def bracket (i j : Label d) : ZMod d := i.1*j.2-i.2*j.1
def ker (i j : Label d) := (d:ℂ)⁻¹ * χ (bracket j i)

theorem cardLabel (d : ℕ) [NeZero d] : (Fintype.card (Label d) : ℝ) = (d:ℝ)^2 := by
  simp [Label, ZMod.card, sq]

theorem synth (i j : Label d) :
    (∑ t, χ (bracket t i) * χ (-bracket t j)) = if i=j then (d:ℂ)^2 else 0 := by
  have val (a b : ZMod d) :
      χ (bracket (a,b) i) * χ (-bracket (a,b) j) =
      χ (a*(i.2-j.2)) * χ (b*(j.1-i.1)) := by
    rw [← χadd, ← χadd]
    congr 1
    unfold bracket
    dsimp only
    ring
  rw [Fintype.sum_prod_type]
  simp_rw [val, ← mul_sum, ← sum_mul, χorth, sub_eq_zero]
  by_cases h : i = j
  · simp [h, sq]
  · have hh : ¬(j.1=i.1 ∧ i.2=j.2) := fun r => h (Prod.ext r.1.symm r.2)
    by_cases h₁ : j.1=i.1
    · simp [h, show i.2 ≠ j.2 from fun e => hh ⟨h₁,e⟩]
    · simp [h,h₁]

theorem fourier (d : ℕ) [NeZero d] : Fourier (d:ℝ) (@ker d) := by
  constructor
  · constructor
    · intro i j
      simp only [ker, map_mul, map_inv₀, map_natCast, χconj]
      rw [show bracket j i = -bracket i j from by unfold bracket; ring]
    · intro i j
      simp only [ker, map_mul, map_inv₀, map_natCast, χconj]
      rw [show bracket (-j) i = -bracket j i from by simp [bracket]; ring]
  · intro i
    simp [ker, bracket, χzero]
  · intro i j t
    have eq : bracket j (i-t) = bracket j i + bracket t j := by
      simp only [bracket, Prod.fst_sub, Prod.snd_sub]
      ring
    simp only [ker, ofReal_natCast, eq, χadd]
    field_simp [dc]
  · intro i j
    have id (t : Label d) : ker i t * ker t j =
        (((d:ℂ)^2)⁻¹) * (χ (bracket t i) * χ (-bracket t j)) := by
      unfold ker
      rw [show bracket j t = -bracket t j from by unfold bracket; ring, ← inv_pow]
      ring
    simp_rw [id, ← mul_sum, synth]
    split <;> simp

omit [NeZero d] in
theorem doubleInjective (hd : Odd d) : Function.Injective (fun w : Label d => w+w) := by
  obtain ⟨k, hk⟩ := hd
  have lin : (2:ZMod d)*(k:ZMod d)+1 = 0 := by
    have h : (d : ZMod d) = ((2*k+1:ℕ) : ZMod d) := congrArg Nat.cast hk
    simpa using h.symm
  have inj (x y : ZMod d) (h : x+x=y+y) : x=y := by
    calc
      _ = ((2:ZMod d)*k+1)*x - (k:ZMod d)*(x+x) := by ring
      _ = ((2:ZMod d)*k+1)*y - (k:ZMod d)*(y+y) := by rw [lin, h, zero_mul, zero_mul]
      _ = y := by ring
  intro x y he
  exact Prod.ext (inj _ _ (congrArg Prod.fst he)) (inj _ _ (congrArg Prod.snd he))

end
end WH10

#print axioms WH10.primitive
#print axioms WH10.synth
#print axioms WH10.fourier
#print axioms WH10.doubleInjective

end

-- Source Audit09Tensor
section

/-! A direct two-vector tensor identity.
We use unnormalized orbit sums and project by the factor (d+1)/(4d).
The two-vector calculation avoids all integration over a continuous family.
-/
namespace Audit09
open Finset Complex Matrix
open scoped ComplexConjugate
noncomputable section

variable {ι V : Type*} [Fintype ι] [Fintype V]

def ip (x y : ι → ℂ) : ℂ := ∑ i, conj (x i) * y i

def pair (x y : V → ι → ℂ) (t : V) (i : ι × ι) : ℂ := x t i.1 * y t i.2

def symPair (x y : V → ι → ℂ) (t : V) (i : ι × ι) : ℂ :=
  pair x y t i + pair y x t i

def outer (u v : V → ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ∑ t, u t i * conj (v t j)

omit [Fintype V] in
theorem inner_pair (x y z w : V → ι → ℂ) (t r : V) :
    ip (pair x y t) (pair z w r) = ip (x t) (z r) * ip (y t) (w r) := by
  unfold ip
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [pair, map_mul]
  ring

omit [Fintype V] in
theorem inner_sym (x y z : V → ι → ℂ) (t r : V) :
    ip (symPair x y t) (pair z z r) = 2 * ip (x t) (z r) * ip (y t) (z r) := by
  have v : ip (symPair x y t) (pair z z r) =
      ip (pair x y t) (pair z z r) + ip (pair y x t) (pair z z r) := by
    unfold ip
    simp_rw [symPair, map_add, add_mul, sum_add_distrib]
  rw [v, inner_pair, inner_pair]
  ring

theorem outer_trace (u : V → ι → ℂ) (norm : ∀ t, ip (u t) (u t) = 1) :
    (outer u u).trace = (Fintype.card V : ℂ) := by
  simp only [outer, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [sum_comm]
  have p (t : V) : (∑ i, u t i * conj (u t i)) = 1 := by
    simpa only [ip, mul_comm (conj _)] using norm t
  simp [p]

theorem outer_kill (u v : V → ι → ℂ)
    (orth : ∀ t r, ip (u t) (v r) = 0) : outer u u * outer v v = 0 := by
  ext i j
  simp only [Matrix.mul_apply, outer, Matrix.of_apply, Matrix.zero_apply]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  have p (k : ι) : u t i * conj (u t k) * (v r k * conj (v r j)) =
      (u t i * conj (v r j)) * (conj (u t k) * v r k) := by ring
  simp_rw [p, ← mul_sum]
  change _ * ip (u t) (v r) = _
  rw [orth, mul_zero]

def vv (a b c e : V → ℂ) (i : V) : ℂ :=
  (a i + e i - I*(b i - c i))/2

def uv (a b c e : V → ℂ) (i : V) : ℂ :=
  (a i - e i - I*(b i + c i))/2

def vu (a b c e : V → ℂ) (i : V) : ℂ :=
  (a i - e i + I*(b i + c i))/2

def crossWeight (p q r t : ℂ) : ℂ :=
  conj p * q + conj q * p + conj r * r + conj t * t

theorem scalarDesign (a p q r t : ℂ) (x y : ℝ)
    (tri : y = 0 ∨ y = 1 ∨ y = -1) (disjoint : x * y = 0)
    (ep : p = a * (1-(y:ℂ)^2+I*x)) (eq : q = a * (1-(y:ℂ)^2-I*x))
    (er : r = a * ((y:ℂ)^2+y)) (et : t = a * ((y:ℂ)^2-y)) :
    p*t = 0 ∧ 2*(p * conj p) + crossWeight p q r t = 4*(a * conj a) := by
  rw [ep, eq, er, et]
  unfold crossWeight
  rcases tri with h|h|h
  · rw [h]
    simp only [ofReal_zero, map_mul, map_add, map_sub, map_pow, map_one, map_zero,
      conj_I, conj_ofReal]
    constructor <;> ring
  · have x0 := (mul_eq_zero.mp disjoint).resolve_right (by rw [h]; norm_num)
    rw [h, x0]
    simp only [ofReal_zero, ofReal_one, map_mul, map_add, map_sub, map_pow, map_one,
      map_zero, conj_I]
    constructor <;> ring
  · have x0 := (mul_eq_zero.mp disjoint).resolve_right (by rw [h]; norm_num)
    rw [h, x0]
    simp only [ofReal_zero, ofReal_one, ofReal_neg, map_mul, map_add, map_sub, map_pow,
      map_neg, map_one, map_zero, conj_I]
    constructor <;> ring

variable [AddCommGroup V] [DecidableEq V]
variable {d : ℝ} {K : V → V → ℂ} {a b c e : V → ℂ}

theorem Raw.scalar (h : Raw d K a b c e)
    (z : Support (mixed d a b) (diagonal d a e)) (i : V) :
    uu a b c e i * vu a b c e i = 0 ∧
    2*(uu a b c e i * conj (uu a b c e i)) +
      crossWeight (uu a b c e i) (vv a b c e i) (uv a b c e i) (vu a b c e i) =
      4*(a i * conj (a i)) := by
  obtain ⟨p,q,r,t⟩ := h.compression z i
  exact scalarDesign _ _ _ _ _ _ _ (z.tri i) (z.disjoint i) p q r t

variable [DecidableEq ι]

def symId (i j : ι × ι) : ℂ := (if i=j then 1 else 0) + (if i.swap=j then 1 else 0)

def Q (u : V → ι → ℂ) := outer (pair u u) (pair u u)
def L (u v : V → ι → ℂ) := outer (symPair u v) (symPair u v)

/-- Raw displacement identities for the two tensor columns and the identity
    symbol. Delta is W_w ⊗ W_w†. The tensor averages have no d^-2 factor. -/
structure Covariant (d : ℝ) (a b c e : V → ℂ) (u v : V → ι → ℂ)
    (Δ : V → ι × ι → ι × ι → ℂ) : Prop where
  norm : ∀ t, ip (u t) (u t) = 1
  shift : ∀ t r, ∃ α : ℂ, ip (u t) (u r) = α*uu a b c e (r-t) ∧
    ip (v t) (u r) = α*vu a b c e (r-t)
  q : ∀ i j, Q u i j = ∑ w, (uu a b c e w * conj (uu a b c e w)) * Δ w i j
  l : ∀ i j, L u v i j = ∑ w,
    crossWeight (uu a b c e w) (vv a b c e w) (uv a b c e w) (vu a b c e w) * Δ w i j
  const : ∀ i j, (∑ w, C d w * Δ w i j) = (d:ℂ) * symId i j

variable {u v : V → ι → ℂ} {Δ : V → ι × ι → ι × ι → ℂ}

omit [Fintype ι] [AddCommGroup V] [DecidableEq V] [DecidableEq ι] in
theorem Q.rows (u : V → ι → ℂ) (i j : ι × ι) :
    Q u i.swap j = Q u i j := by
  simp only [Q, outer, Matrix.of_apply, pair, Prod.fst_swap, Prod.snd_swap]
  apply sum_congr rfl
  intro t _
  ring

omit [Fintype ι] [AddCommGroup V] [DecidableEq V] [DecidableEq ι] in
theorem Q.cols (u : V → ι → ℂ) (i j : ι × ι) :
    Q u i j.swap = Q u i j := by
  simp only [Q, outer, Matrix.of_apply, pair, Prod.fst_swap, Prod.snd_swap]
  apply sum_congr rfl
  intro t _
  rw [mul_comm (u t j.2)]

theorem Covariant.kill (h : Raw d K a b c e)
    (z : Support (mixed d a b) (diagonal d a e)) (w : Covariant d a b c e u v Δ) :
    L u v * Q u = 0 := by
  apply outer_kill
  intro t r
  obtain ⟨α, l, m⟩ := w.shift t r
  rw [inner_sym, l, m]
  calc
    _ = 2*α^2*(uu a b c e (r-t)*vu a b c e (r-t)) := by ring
    _ = 0 := by rw [(h.scalar z _).1, mul_zero]

theorem Covariant.design (h : Raw d K a b c e)
    (z : Support (mixed d a b) (diagonal d a e)) (w : Covariant d a b c e u v Δ)
    (i j : ι × ι) :
    ((d:ℂ)+1)*(2*Q u i j + L u v i j) = 4*((d:ℂ)*symId i j) := by
  rw [w.q, w.l, ← w.const, mul_sum, ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [← mul_assoc, ← add_mul, (h.scalar z r).2]
  change ((d:ℂ)+1)*(4*(a r * conj (a r)) * Δ r i j) =
    4*((1+delta d r)*Δ r i j)
  rw [← h.sic]
  ring

omit [AddCommGroup V] [DecidableEq V] in
theorem sym_rows (u : V → ι → ℂ) (i j : ι × ι) :
    (∑ k, symId i k * Q u k j) = 2*Q u i j := by
  simp only [symId, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq,
    mem_univ, if_true, Q.rows, two_mul]

theorem Covariant.quadratic (h : Raw d K a b c e)
    (z : Support (mixed d a b) (diagonal d a e)) (w : Covariant d a b c e u v Δ)
    (i j : ι × ι) :
    ((d:ℂ)+1)*(Q u * Q u) i j = 4*(d:ℂ)*Q u i j := by
  have pq : ∀ t, ((d:ℂ)+1)*(2*Q u i t+L u v i t)*Q u t j =
      4*((d:ℂ)*symId i t)*Q u t j := fun t => congrArg (· * Q u t j) (w.design h z i t)
  have he := sum_congr (s₁ := (univ : Finset (ι × ι))) rfl (fun t _ => pq t)
  have ex (t : ι × ι) : ((d:ℂ)+1)*(2*Q u i t+L u v i t)*Q u t j =
      (2*((d:ℂ)+1))*(Q u i t * Q u t j) + ((d:ℂ)+1)*(L u v i t*Q u t j) := by ring
  have ey (t : ι × ι) : 4*((d:ℂ)*symId i t)*Q u t j =
      4*(d:ℂ)*(symId i t*Q u t j) := by ring
  simp_rw [ex, ey, sum_add_distrib, ← mul_sum, sym_rows, ← Matrix.mul_apply,
    w.kill h z, Matrix.zero_apply, mul_zero, add_zero] at he
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [← mul_assoc, he]
  ring

def scale (d : ℝ) : ℂ := ((d:ℂ)+1)/(4*(d:ℂ))
def P (d : ℝ) (u : V → ι → ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun i j => scale d * Q u i j

theorem scale_eq (d : ℝ) (hd : d ≠ 0) : (4*(d:ℂ))*scale d = d+1 := by
  have nc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) nc)

theorem Covariant.idempotent (h : Raw d K a b c e) (hd : d ≠ 0)
    (z : Support (mixed d a b) (diagonal d a e)) (w : Covariant d a b c e u v Δ) :
    P d u * P d u = P d u := by
  have nc : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  ext i j
  have ex (k : ι × ι) : scale d * Q u i k * (scale d * Q u k j) =
      scale d ^2*(Q u i k * Q u k j) := by ring
  simp only [P, Matrix.mul_apply, Matrix.of_apply, ex, ← mul_sum]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) nc)
  rw [← Matrix.mul_apply]
  calc
    _ = scale d * (4*(d:ℂ)*scale d) * (Q u * Q u) i j := by ring
    _ = scale d * (((d:ℂ)+1) * (Q u * Q u) i j) := by rw [scale_eq d hd]; ring
    _ = _ := by rw [w.quadratic h z]; ring

theorem Covariant.trace (h : Raw d K a b c e) (hd : d ≠ 0)
    (w : Covariant d a b c e u v Δ) :
    4 * (P d u).trace = (d:ℂ)*(d+1) := by
  have norm (t : V) : ip (pair u u t) (pair u u t) = 1 := by
    rw [inner_pair, w.norm, one_mul]
  have qt : (Q u).trace = (d:ℂ)^2 := by
    rw [Q, outer_trace _ norm]
    exact_mod_cast congrArg Complex.ofReal h.card
  have pt : (P d u).trace = scale d * (Q u).trace := by
    simp [Matrix.trace, P, mul_sum]
  rw [pt, qt]
  calc
    _ = d*(4*(d:ℂ)*scale d) := by ring
    _ = _ := by rw [scale_eq d hd]

theorem Covariant.coefficient (h : Raw d K a b c e) (hd : d ≠ 0)
    (l : ∀ i, linearCoeff a b c i = 0)
    (z : Support (mixed d a b) (diagonal d a e)) (k : Fourier d K)
    (w : Covariant d a b c e u v Δ) (i j : ι × ι) :
    2*((d:ℂ)^2 * P d u i j) =
      ∑ t, ((d:ℂ)*s (mixed d a b) t - conv (g (mixed d a b)) (g (mixed d a b)) t)*Δ t i j := by
  simp only [P, Matrix.of_apply, w.q, mul_sum]
  apply sum_congr rfl
  intro t _
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  calc
    _ = (d:ℂ) * (4*(d:ℂ)*scale d) *
      (uu a b c e t * conj (uu a b c e t)) * Δ t i j := by ring
    _ = _ := by rw [scale_eq d hd, h.numerator l z k]; ring

end
end Audit09

#print axioms Audit09.inner_sym
#print axioms Audit09.Covariant.kill
#print axioms Audit09.Covariant.design
#print axioms Audit09.Covariant.idempotent
#print axioms Audit09.Covariant.trace
#print axioms Audit09.Covariant.coefficient

end

-- Source WH10Overlap
section

/-! Derivation of the mixed Fourier identity for the actual cyclic action.
The phase is evaluated at the source coordinate, so the representative is Xᵃ Zᵇ. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d]

def orb (x : Vec d) (t : Label d) (i : ZMod d) : ℂ :=
  χ (t.2*(i-t.1)) * x (i-t.1)

def D (t : Label d) (i j : ZMod d) : ℂ :=
  if i-t.1 = j then χ (t.2*j) else 0

def A (x y : Vec d) (t : Label d) := ip x (orb y t)

omit [NeZero d] in
theorem orb_zero (x : Vec d) : orb x 0 = x := by
  funext i
  simp [orb, χzero]

theorem A_zero (x y : Vec d) : A x y 0 = ip x y := by rw [A, orb_zero]

theorem ip_flip (x y : Vec d) : ip y x = conj (ip x y) := by
  simp only [ip, map_sum, map_mul, starRingEnd_self_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

theorem shift (x y : Vec d) (t r : Label d) :
    ip (orb x t) (orb y r) = χ (t.2*(t.1-r.1))*A x y (r-t) := by
  simp only [A, ip, mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight t.1)
  intro k
  simp only [orb, Equiv.coe_addRight, Prod.fst_sub, Prod.snd_sub, add_sub_cancel_right,
    map_mul, χconj]
  have e : χ (t.2*(t.1-r.1)) * χ ((r.2-t.2)*(k-(r.1-t.1))) =
      χ (-(t.2*k)) * χ (r.2*(k+t.1-r.1)) := by
    rw [← χadd, ← χadd]
    congr 1
    ring
  rw [show k+t.1-r.1 = k-(r.1-t.1) from by ring] at e ⊢
  linear_combination conj (x k) * y (k-(r.1-t.1)) * e

theorem rev (x y : Vec d) (t : Label d) :
    A x y (-t) * conj (A x x (-t)) = A x x t * conj (A y x t) := by
  have e (z : Vec d) : conj (A z x t) = χ (t.2*t.1) * A x z (-t) := by
    have h := shift x z t 0
    rw [orb_zero, ip_flip, ← A] at h
    simpa using h
  have f := congrArg (starRingEnd ℂ) (e x)
  rw [starRingEnd_self_apply, map_mul, χconj] at f
  rw [e, f]
  calc
    _ = χ (-(t.2*t.1)) * χ (t.2*t.1) *
        (A x y (-t) * conj (A x x (-t))) := by rw [← χadd, neg_add_cancel, χzero, one_mul]
    _ = _ := by ring

/-- Linear matrix coefficient expansion in the standard coordinate basis. -/
theorem expansion (x y : Vec d) (w : Label d) :
    A x y w = ∑ i, ∑ j, (conj (x i) * y j) * D w i j := by
  simp only [A, ip, orb, D, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  apply sum_congr rfl
  intro i _
  ring

/-- A single matrix entry of the rank-one orbit determines a Fourier coefficient. -/
def entry (x y : Vec d) (i j : ZMod d) (t : Label d) :=
  orb x t i * conj (orb y t j)

theorem entry_fourier (x y : Vec d) (i j : ZMod d) (w : Label d) :
    dft ker (entry x y i j) w = conj (A x y w) * D w i j := by
  have p (a b : ZMod d) :
      ker w (a,b) * entry x y i j (a,b) =
      ((d:ℂ)⁻¹ * χ (a*w.2) * x (i-a) * conj (y (j-a))) * χ (b*(i-w.1-j)) := by
    simp only [ker, entry, orb, bracket, map_mul, χconj]
    have e : χ (a*w.2-b*w.1) * χ (b*(i-a)) * χ (-(b*(j-a))) =
        χ (a*w.2)*χ (b*(i-w.1-j)) := by
      simp only [← χadd]
      congr 1
      ring
    linear_combination (d:ℂ)⁻¹ * x (i-a) * conj (y (j-a)) * e
  rw [dft, Fintype.sum_prod_type, D]
  simp_rw [p, ← mul_sum, χorth, sub_eq_zero]
  split
  · next h =>
    simp only [A, ip, map_sum, sum_mul]
    apply Fintype.sum_bijective (fun a : ZMod d => i-a)
      (Function.Involutive.bijective (fun a => sub_sub_cancel i a))
    intro a
    simp only [orb, map_mul, starRingEnd_self_apply, χconj]
    rw [show i-a-w.1 = j-a from by rw [sub_right_comm, h]]
    have e : χ (-(w.2*(j-a))) * χ (w.2*j) = χ (a*w.2) := by
      rw [← χadd]
      congr 1
      ring
    rw [← e, mul_comm _ (d:ℂ)]
    simp only [← mul_assoc, mul_inv_cancel₀ (dc d), one_mul]
    ring
  · simp

theorem mixedFourier (p q r u : Vec d) (w : Label d) :
    dft ker (fun t => A p q t * conj (A r u t)) w = A p r w * conj (A q u w) := by
  have point (t : Label d) :
      A p q t * conj (A r u t) =
        ∑ i, ∑ j, (conj (p i)*r j) * entry q u i j t := by
    simp only [A, ip, map_sum, sum_mul, mul_sum, map_mul, starRingEnd_self_apply]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold entry
    ring
  rw [dft, expansion p r]
  simp_rw [point, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [mul_left_comm (ker w _) (conj (p i)*r j), ← mul_sum]
  change _ * dft ker (entry q u i j) w = _
  rw [entry_fourier]
  ring

theorem mixedSum (p q r u : Vec d) :
    (∑ t, A p q t * conj (A r u t)) = (d:ℂ)*ip p r*conj (ip q u) := by
  have m := mixedFourier p q r u 0
  simp only [dft, ker, bracket, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, χzero,
    mul_one, ← mul_sum, A_zero] at m
  rw [mul_assoc, ← m, mul_inv_cancel_left₀ (dc d)]

end
end WH10

#print axioms WH10.shift
#print axioms WH10.rev
#print axioms WH10.entry_fourier
#print axioms WH10.mixedFourier
#print axioms WH10.mixedSum

end

-- Source WH10Twirl
section

/-! A coordinate proof of the tensor twirl, including all normalization constants.
This gives the second design moment without a spectral theorem. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d]

theorem parseval (u v : Label d → ℂ) :
    (∑ t, u t * conj (v t)) = ∑ w, dft ker u w * conj (dft ker v w) := by
  have adj (h : Label d → ℂ) :
      (∑ t, dft ker u t * conj (h t)) = ∑ w, u w * conj (dft ker h w) := by
    simp only [dft, map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro t _
    rw [← (fourier d).swap]
    ring
  rw [adj]
  simp_rw [(fourier d).inv]

/-- Matrix coefficient of D_w ⊗ D_w† in the product basis. -/
def Δ (w i j : Label d) := D w i.1 j.1 * conj (D w j.2 i.2)

theorem twirl (x y z u : Vec d) (i j : Label d) :
    outer (pair (orb x) (orb y)) (pair (orb z) (orb u)) i j =
      ∑ w, (conj (A x z w) * A u y w) * Δ w i j := by
  have eq (t : Label d) :
      pair (orb x) (orb y) t i * conj (pair (orb z) (orb u) t j) =
      entry x z i.1 j.1 t * conj (entry u y j.2 i.2 t) := by
    simp only [pair, entry, map_mul, starRingEnd_self_apply]
    ring
  simp only [outer, Matrix.of_apply, eq]
  rw [parseval]
  apply sum_congr rfl
  intro w _
  simp only [entry_fourier, map_mul, starRingEnd_self_apply, Δ]
  ring

theorem qSymbol (x : Vec d) (i j : Label d) :
    Q (orb x) i j = ∑ w, (A x x w * conj (A x x w)) * Δ w i j := by
  rw [Q, twirl]
  exact sum_congr rfl fun w _ => by rw [mul_comm (conj _)]

theorem lSymbol (x y : Vec d) (i j : Label d) :
    L (orb x) (orb y) i j = ∑ w,
      crossWeight (A x x w) (A y y w) (A x y w) (A y x w) * Δ w i j := by
  have decomp :
      L (orb x) (orb y) i j =
      outer (pair (orb x) (orb y)) (pair (orb x) (orb y)) i j +
      outer (pair (orb y) (orb x)) (pair (orb y) (orb x)) i j +
      outer (pair (orb x) (orb y)) (pair (orb y) (orb x)) i j +
      outer (pair (orb y) (orb x)) (pair (orb x) (orb y)) i j := by
    simp only [L, outer, Matrix.of_apply, symPair, map_add, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  rw [decomp]
  simp only [twirl, ← sum_add_distrib, crossWeight, add_mul]

theorem deltaSymbol (i j : Label d) :
    (∑ w, Δ w i j) = if i.swap = j then (d:ℂ) else 0 := by
  have eq (a b : ZMod d) :
      Δ (a,b) i j =
        if i.1-j.1=a then
          if j.2-i.2=a then χ (b*(j.1-i.2)) else 0
        else 0 := by
    simp only [Δ, D, sub_eq_iff_eq_add']
    by_cases h : i.1 = a+j.1
    · by_cases k : j.2 = a+i.2
      · simp only [h, k, add_comm a, if_true, χconj, ← χadd]
        congr 1
        ring
      · have k' : j.2 ≠ i.2 + a := by rwa [add_comm]
        simp [k, h, k']
    · have h' : i.1 ≠ j.1 + a := by rwa [add_comm]
      simp [h, h']
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [eq, sum_ite_eq, mem_univ, if_true]
  by_cases k : j.2-i.2 = i.1-j.1
  · simp only [if_pos k, χorth, sub_eq_zero]
    by_cases h : j.1 = i.2
    · rw [h] at k
      have hh : i.swap = j := Prod.ext h.symm (sub_left_inj.mp k).symm
      rw [if_pos h, if_pos hh]
    · rw [if_neg h, if_neg (show i.swap ≠ j from fun he => h (congrArg Prod.fst he).symm)]
  · have ne : i.swap ≠ j := by
      rintro rfl
      simp at k
    simp [k, ne]

omit [NeZero d] in
theorem deltaZero (i j : Label d) : Δ 0 i j = if i=j then 1 else 0 := by
  simp only [Δ, D, Prod.fst_zero, Prod.snd_zero, sub_zero, zero_mul,
    χzero, apply_ite (conj : ℂ → ℂ), map_zero, map_one]
  simp only [Prod.ext_iff, eq_comm (a := j.2)]
  split_ifs <;> simp_all

theorem constSymbol (i j : Label d) :
    (∑ w, C d w * Δ w i j) = ((d:ℝ):ℂ) * symId i j := by
  simp only [C, delta, add_mul, one_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, deltaZero, deltaSymbol, symId, ofReal_natCast]
  split_ifs <;> ring

/-- The normalized physical cyclic equations in the complex coordinate basis. -/
structure Fid (x : Vec d) : Prop where
  unit : ip x x = 1
  sic : ∀ t, ((d:ℂ)+1)*(A x x t * conj (A x x t)) = C d t

variable {x : Vec d}

theorem Fid.design (h : Fid x) (i j : Label d) :
    ((d:ℂ)+1)*Q (orb x) i j = (d:ℂ)*symId i j := by
  rw [qSymbol, mul_sum]
  simp_rw [← mul_assoc ((d:ℂ)+1) _ (Δ _ _ _), h.sic]
  simpa only [ofReal_natCast] using constSymbol i j

end
end WH10

#print axioms WH10.parseval
#print axioms WH10.twirl
#print axioms WH10.qSymbol
#print axioms WH10.lSymbol
#print axioms WH10.constSymbol
#print axioms WH10.Fid.design

end

-- Source WH10Physical
section

/-! Discharge every raw scalar input directly from the physical equations.
The correction direction has no prescribed length or inner product with the tangent. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d]

def tensor (p q : Vec d) (i : Label d) := p i.1 * q i.2

theorem tensorIp (p q r u : Vec d) :
    ip (tensor p q) (tensor r u) = ip p r * ip q u :=
  inner_pair (fun _ : Unit => p) (fun _ => q) (fun _ => r) (fun _ => u) () ()

theorem contractQ (x : Vec d) (ξ η : Label d → ℂ) :
    (∑ t, ip ξ (pair (orb x) (orb x) t) * conj (ip η (pair (orb x) (orb x) t))) =
    ∑ i, ∑ j, (conj (ξ i) * η j) * Q (orb x) i j := by
  simp only [ip, map_sum, map_mul, starRingEnd_self_apply, Q, outer, Matrix.of_apply]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  ring

theorem contractSym (p q r u : Vec d) :
    (∑ i, ∑ j, (conj (tensor p q i) * tensor r u j) * symId i j) =
       ip p r * ip q u + ip p u * ip q r := by
  simp only [symId, mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq,
    mem_univ, if_true]
  have h (i : Label d) : tensor r u i.swap = tensor u r i := mul_comm _ _
  simp_rw [h]
  exact congrArg₂ (· + ·) (tensorIp p q r u) (tensorIp p q u r)

variable {x z : Vec d}

theorem Fid.frame (h : Fid x) (p q r u : Vec d) :
    ((d:ℂ)+1)*(∑ t, (A p x t*A q x t)*conj (A r x t*A u x t)) =
      (d:ℂ)*(ip p r * ip q u + ip p u * ip q r) := by
  have eq (a b : Vec d) (t : Label d) :
      A a x t * A b x t = ip (tensor a b) (pair (orb x) (orb x) t) :=
    (tensorIp a b (orb x t) (orb x t)).symm
  simp_rw [eq]
  rw [contractQ, ← contractSym]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm _ _ (Q _ _ _), h.design]
  ring

theorem Fid.vanish (h : Fid x) (p q r u : Vec d) (hr : ip q r = 0) (hu : ip q u = 0) :
    (∑ t, (A p x t*A q x t)*conj (A r x t*A u x t)) = 0 := by
  have e := h.frame p q r u
  rw [hr, hu, mul_zero, mul_zero, add_zero, mul_zero] at e
  have nz : ((d:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  exact (mul_eq_zero.mp e).resolve_left nz

theorem revnorm (x y : Vec d) (t : Label d) :
    A x y (-t) * conj (A x y (-t)) = A y x t * conj (A y x t) := by
  have h := shift x y t 0
  rw [orb_zero, ip_flip, ← A] at h
  simp only [Prod.fst_zero, sub_zero, zero_sub] at h
  have c := congrArg (starRingEnd ℂ) h
  rw [starRingEnd_self_apply, map_mul, χconj] at c
  rw [h, c]
  calc
    _ = χ (-(t.2*t.1))*χ (t.2*t.1)*(A x y (-t)*conj (A x y (-t))) := by
      rw [← χadd, neg_add_cancel, χzero, one_mul]
    _ = _ := by ring

theorem Fid.square (h : Fid x) (o : ip x z = 0) :
    (∑ t, (A x z t * conj (A x x t))^2) = 0 := by
  rw [← Equiv.sum_comp (Equiv.neg (Label d)), ← h.vanish x x z z o o]
  apply sum_congr rfl
  intro t _
  rw [Equiv.neg_apply, rev, map_mul]
  ring

theorem Fid.mixedFrame (h : Fid x) (o : ip x z = 0) (b : Vec d) (v : ip x b = 0) :
    (∑ i, (A x z i * conj (A x z i)) * (A x b i * conj (A x x i))) = 0 := by
  rw [← Equiv.sum_comp (Equiv.neg (Label d)), ← h.vanish z x z b o v]
  apply sum_congr rfl
  intro t _
  rw [Equiv.neg_apply, revnorm, rev, map_mul]
  ring

theorem flip_zero (h : ip x z = 0) : ip z x = 0 := by
  rw [ip_flip, h, map_zero]

theorem Fid.raw (h : Fid x) (o : ip x z = 0) (n : ip z z = 1) :
    Raw (d:ℝ) ker (A x x) (A x z) (A z x) (A z z) := by
  have ox := flip_zero o
  refine ⟨(fourier d).toKernel, cardLabel d, ?_, ?_, ?_, ?_, ?_, rev x z, h.square o,
    ?_, ?_, ?_, ?_, mixedFourier x z x x, mixedFourier x z x z, mixedFourier x z z z⟩
  · rw [A_zero, h.unit]
  · rw [A_zero, o]
  · rw [A_zero, ox]
  · rw [A_zero, n]
  · intro i
    rw [ofReal_natCast]
    exact h.sic i
  · simp [mixedSum, o]
  · simp [mixedSum, h.unit, n]
  · simp [mixedSum, ox]
  · simp [mixedSum, n]

theorem Fid.direction (h : Fid x) (o : ip x z = 0) (b : Vec d) (v : ip x b = 0) :
    Direction (A x x) (A x z) (A z z) (A x b) (A b x) := by
  refine ⟨?_, rev x b, ?_, ?_, h.mixedFrame o b v⟩
  · rw [A_zero,v]
  · simp [mixedSum, flip_zero v]
  · simp [mixedSum, o]

/-- Linearized coefficient in an arbitrary horizontal direction. -/
def Lin (x z : Vec d) := linearCoeff (A x x) (A x z) (A z x)

/-- Quadratic coefficient in a unit horizontal direction. -/
def Quad (x z : Vec d) := quadCoeff (A x x) (A x z) (A z x) (A z z)

def H (x z : Vec d) := mixed d (A x x) (A x z)
def M (x z : Vec d) := diagonal d (A x x) (A z z)
def T (x z : Vec d) := test (H x z) (M x z)

structure Tangent (x z : Vec d) : Prop where
  horiz : ip x z = 0
  unit : ip z z = 1
  lin : ∀ i, Lin x z i = 0

theorem Fid.normal (h : Fid x) (t : Tangent x z) (b : Vec d) (v : ip x b = 0) :
    (∑ i, T x z i * Lin x b i) = 0 := by
  have nz : (d:ℝ)+1 ≠ 0 := by positivity
  apply mul_left_cancel₀ nz
  rw [mul_zero, mul_sum]
  simp_rw [mul_left_comm ((d:ℝ)+1) (T x z _)]
  exact (h.raw t.horiz t.unit).annihilate t.lin (h.direction t.horiz b v)

theorem Fid.support (h : Fid x) (t : Tangent x z)
    (testZero : (∑ i, T x z i * Quad x z i) = 0) : Support (H x z) (M x z) := by
  have raw := h.raw t.horiz t.unit
  apply (raw.moments t.lin).support
  simp_rw [← raw.quadratic t.lin, mul_left_comm _ ((d:ℝ)+1), ← mul_sum]
  change ((d:ℝ)+1) * (∑ i, T x z i * Quad x z i) = 0
  rw [testZero, mul_zero]

end
end WH10

#print axioms WH10.Fid.frame
#print axioms WH10.Fid.raw
#print axioms WH10.Fid.direction
#print axioms WH10.Fid.normal
#print axioms WH10.Fid.support

end

-- Source WH10Covariance
section

/-! The two orthogonal combinations (x ± i z)/√2 give the exact
tensor columns in the projection calculation. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d]

theorem A_left (p q r : Vec d) (a b : ℂ) (w : Label d) :
    A (a • p + b • q) r w = conj a * A p r w + conj b * A q r w := by
  simp only [A, ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem A_right (p q r : Vec d) (a b : ℂ) (w : Label d) :
    A p (a • q + b • r) w = a * A p q w + b * A p r w := by
  simp only [A, ip, orb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem A_scale (p q : Vec d) (a b : ℂ) (w : Label d) :
    A (a • p) (b • q) w = (conj a * b) * A p q w := by
  simp only [A, ip, orb, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def τ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem τsq : conj τ * τ = 1/2 := by
  unfold τ
  rw [map_inv₀, conj_ofReal, ← sq, inv_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

def plus (x z : Vec d) := τ • ((1:ℂ) • x + I • z)
def minus (x z : Vec d) := τ • ((1:ℂ) • x + (-I) • z)

theorem doubled (x z : Vec d) :
    A (plus x z) (plus x z) = uu (A x x) (A x z) (A z x) (A z z) ∧
    A (minus x z) (minus x z) = vv (A x x) (A x z) (A z x) (A z z) ∧
    A (plus x z) (minus x z) = uv (A x x) (A x z) (A z x) (A z z) ∧
    A (minus x z) (plus x z) = vu (A x x) (A x z) (A z x) (A z z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext w <;>
    simp only [plus, minus, uu, vv, uv, vu, A_scale, A_left, A_right, τsq, map_one,
      map_neg, conj_I] <;> ring_nf <;> simp only [I_sq] <;> ring

variable {x z : Vec d}

theorem Fid.covariance (h : Fid x) (o : ip x z = 0) (n : ip z z = 1) :
    Covariant (d:ℝ) (A x x) (A x z) (A z x) (A z z)
      (orb (plus x z)) (orb (minus x z)) Δ := by
  obtain ⟨u,v,b,c⟩ := doubled x z
  refine ⟨?_, ?_, ?_, ?_, constSymbol⟩
  · intro t
    rw [shift, u, sub_self, sub_self, uu, A_zero, A_zero, A_zero, A_zero, h.unit,
      n, o, flip_zero o, sub_self, mul_zero, χzero]
    ring
  · intro t r
    exact ⟨χ (t.2*(t.1-r.1)), by rw [shift, u], by rw [shift, c]⟩
  · intro i j
    rw [qSymbol, u]
  · intro i j
    rw [lSymbol, u, v, b, c]

/-- Every nonzero tensor coefficient is an actual cyclic phase. -/
theorem tensorPhases (w i j : Label d) :
    Δ w i j = 0 ∨ ∃ shift : ZMod d → ZMod d, ∀ k, χ (shift k) = Δ w i j * χ k := by
  unfold Δ D
  split
  · split
    · right
      rw [χconj, ← χadd]
      exact ⟨fun k => (w.2*j.1 + -(w.2*i.2)) + k, fun k => χadd _ k⟩
    · left
      rw [map_zero, mul_zero]
  · exact Or.inl (zero_mul _)

end
end WH10

#print axioms WH10.doubled
#print axioms WH10.Fid.covariance
#print axioms WH10.tensorPhases

end

-- Source CyclicRanks
section

/-! The even-order obstruction on the invariant range of the tensor twirl.
The argument uses determinants of the restricted endomorphisms. -/
namespace CyclicWH
noncomputable section
open LinearMap Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem order_divides_twice_rank {d : ℕ} {ζ : K} (hz : IsPrimitiveRoot ζ d)
    (X Z : V →ₗ[K] V) (hx : Function.Injective X) (hz' : Function.Injective Z)
    (comm : Z.comp X = (ζ ^ 2) • (X.comp Z)) :
    d ∣ 2 * finrank K V := by
  have detx : LinearMap.det X ≠ 0 := by
    rw [Ne, det_eq_zero_iff_ker_ne_bot, ker_eq_bot.mpr hx]
    simp
  have detz : LinearMap.det Z ≠ 0 := by
    rw [Ne, det_eq_zero_iff_ker_ne_bot, ker_eq_bot.mpr hz']
    simp
  have eq := congrArg (fun A : V →ₗ[K] V => LinearMap.det A) comm
  change LinearMap.det (Z.comp X) = LinearMap.det ((ζ ^ 2) • (X.comp Z)) at eq
  rw [det_smul, det_comp, det_comp, mul_comm (LinearMap.det Z)] at eq
  apply hz.dvd_of_pow_eq_one
  rw [pow_mul]
  exact mul_right_cancel₀ (mul_ne_zero detx detz) (eq.symm.trans (one_mul _).symm)

theorem invariant_rank {d : ℕ} {ζ : K} (hz : IsPrimitiveRoot ζ d)
    (Q X Z : V →ₗ[K] V) (hx : Function.Injective X) (hz' : Function.Injective Z)
    (comm : Z.comp X = (ζ ^ 2) • (X.comp Z))
    (hX : X.comp Q = Q.comp X) (hZ : Z.comp Q = Q.comp Z) :
    d ∣ 2 * finrank K (range Q) := by
  have hmem {A : V →ₗ[K] V} (h : A.comp Q = Q.comp A) :
      ∀ v ∈ range Q, A v ∈ range Q := by
    rintro _ ⟨v, rfl⟩
    exact ⟨A v, (LinearMap.congr_fun h v).symm⟩
  apply order_divides_twice_rank hz (X.restrict (hmem hX)) (Z.restrict (hmem hZ))
  · exact fun _ _ he => Subtype.ext (hx (congrArg Subtype.val he))
  · exact fun _ _ he => Subtype.ext (hz' (congrArg Subtype.val he))
  · ext v
    exact LinearMap.congr_fun comm v.val

variable [CharZero K]

theorem scalar_rank {n : ℕ} (Q : V →ₗ[K] V)
    (tr : trace K V Q = 1) (quad : (n : K) • (Q.comp Q) = (4 : K) • Q) :
    4 * finrank K (range Q) = n := by
  have h : (n : K) • (Q.rangeRestrict.comp (range Q).subtype) =
      (4 : K) • (LinearMap.id : range Q →ₗ[K] range Q) := by
    ext x
    obtain ⟨x, ⟨y, rfl⟩⟩ := x
    exact LinearMap.congr_fun quad y
  have ht := congrArg (trace K (range Q)) h
  rw [map_smul, map_smul, trace_id,
    trace_comp_comm' (range Q).subtype Q.rangeRestrict] at ht
  change (n : K) • trace K V Q = (4 : K) • (finrank K (range Q) : K) at ht
  rw [tr, smul_eq_mul, smul_eq_mul, mul_one] at ht
  exact_mod_cast ht.symm

theorem even_obstruction {d : ℕ} {ζ : K} (hz : IsPrimitiveRoot ζ d)
    (hd : 0 < d) (he : Even d)
    (Q X Z : V →ₗ[K] V) (hx : Function.Injective X) (hz' : Function.Injective Z)
    (comm : Z.comp X = (ζ ^ 2) • (X.comp Z))
    (hX : X.comp Q = Q.comp X) (hZ : Z.comp Q = Q.comp Z)
    (tr : trace K V Q = 1)
    (quad : (↑(d * (d+1)) : K) • (Q.comp Q) = (4 : K) • Q) : False := by
  obtain ⟨k, hk⟩ := invariant_rank hz Q X Z hx hz' comm hX hZ
  have hn := scalar_rank (n := d * (d+1)) Q tr quad
  have h : d * (2*k) = d * (d+1) := by
    calc
      _ = 2 * (d*k) := by ring
      _ = 2 * (2 * finrank K (range Q)) := by rw [← hk]
      _ = 4 * finrank K (range Q) := by ring
      _ = _ := hn
  have heq := Nat.eq_of_mul_eq_mul_left hd h
  obtain ⟨a, ha⟩ := he
  omega

/-- The averaged two-design identity and two vanishing products supply the
    quadratic operator relation. No spectral decomposition is used. -/
theorem even_no_circle {d : ℕ} {ζ : K} (hz : IsPrimitiveRoot ζ d)
    (hd : 0 < d) (he : Even d)
    (Q L J X Z : V →ₗ[K] V) (hx : Function.Injective X) (hz' : Function.Injective Z)
    (comm : Z.comp X = (ζ ^ 2) • (X.comp Z))
    (hX : X.comp Q = Q.comp X) (hZ : Z.comp Q = Q.comp Z)
    (tr : trace K V Q = 1) (sym : J.comp Q = Q) (ort : L.comp Q = 0)
    (design : ∀ a : V, (↑(d * (d+1)) : K) •
      (Q a + Q a + (L (a + J a) + J (L (a + J a)))) = (4 : K) • (a + J a)) :
    False := by
  apply even_obstruction hz hd he Q X Z hx hz' comm hX hZ tr
  ext a
  change (↑(d * (d+1)) : K) • Q (Q a) = (4 : K) • Q a
  have sj : J (Q a) = Q a := LinearMap.congr_fun sym a
  have zl : L (Q a) = 0 := LinearMap.congr_fun ort a
  have h := design (Q a)
  rw [sj, map_add L, zl, add_zero, map_zero, add_zero, add_zero, smul_add, smul_add] at h
  rw [← two_smul K, ← two_smul K] at h
  exact (smul_right_injective V (by norm_num : (2 : K) ≠ 0)) h

end
end CyclicWH

#print axioms CyclicWH.order_divides_twice_rank
#print axioms CyclicWH.invariant_rank
#print axioms CyclicWH.scalar_rank
#print axioms CyclicWH.even_obstruction

#print axioms CyclicWH.even_no_circle

end

-- Source SwapRank
section
open Matrix Finset

/-! A scaled projection whose rows and columns are fixed by the swap.
Reduction modulo the ideal (2) is used only to test a determinant.
In particular there is no rank preservation assumption and no field
of characteristic two is required. -/

namespace CyclicWH
noncomputable section

variable {ι R K : Type*} [Fintype ι] [CommRing R] [Field K]

theorem sum_swap_fixed (w : ι × ι → R) (sym : ∀ i j, w (i,j) = w (j,i))
    (two : (2:R) = 0) : ∑ a, w a = ∑ i, w (i,i) := by
  classical
  have t : ∑ a : ι × ι, (if a.1 = a.2 then 0 else w a) = 0 := by
    refine Finset.sum_involution (fun a _ => a.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ _
      change (if i = j then 0 else w (i,j)) + (if j = i then 0 else w (j,i)) = 0
      by_cases h : i = j
      · simp [h]
      · rw [if_neg h, if_neg (Ne.symm h), sym i j, ← two_mul, two, zero_mul]
    · rintro ⟨i,j⟩ _ hn eq
      have e : j = i := congrArg Prod.fst eq
      subst j
      simp at hn
    · intros
      exact mem_univ _
    · intros
      exact Prod.swap_swap _
  calc
    _ = ∑ a : ι × ι, ((if a.1 = a.2 then w a else 0) +
                         (if a.1 = a.2 then 0 else w a)) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a.1 = a.2 <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib, t, add_zero, Fintype.sum_prod_type]
      simp

theorem swap_scaled_rank (φ : R →+* K) (inj : Function.Injective φ)
    (hn : ¬ IsUnit (2:R)) (c : R) (hc : ∃ t, c = 1 + 2*t)
    (A : Matrix (ι × ι) (ι × ι) R)
    (rs : ∀ i j b, A (i,j) b = A (j,i) b)
    (cs : ∀ b i j, A b (i,j) = A b (j,i))
    (sq : A * A = c • A) :
    (A.map φ).rank ≤ Fintype.card ι := by
  classical
  let L : Matrix (ι × ι) ι R := Matrix.of (fun a i => A a (i,i))
  let N : Matrix ι (ι × ι) R := Matrix.of (fun i a => A (i,i) a)
  let T : Matrix (ι × ι) (ι × ι) R := (c*c) • 1 - A * A + L * N
  let I := Ideal.span ({2} : Set R)
  have hi : I ≠ ⊤ := fun he => hn (Ideal.span_singleton_eq_top.mp he)
  letI := Ideal.Quotient.nontrivial hi
  let q := Ideal.Quotient.mk I
  have h2 : q 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h2' : (2 : (R ⧸ I)) = 0 := by rw [← h2, map_ofNat]
  have hc' : q c = 1 := by
    obtain ⟨t,ht⟩ := hc
    rw [ht, map_add, map_one, map_mul, h2, zero_mul, add_zero]
  have red : q.mapMatrix (A*A) = q.mapMatrix (L*N) := by
    ext a b
    change q ((A * A) a b) = q ((L * N) a b)
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, map_sum]
    exact sum_swap_fixed (fun k => q (A a k * A k b))
      (fun i j => by simp only [rs i j b, cs a i j]) h2'
  have one : q.mapMatrix T = 1 := by
    have unit : q.mapMatrix ((c*c) • (1 : Matrix (ι × ι) (ι × ι) R)) = 1 := by
      ext a b
      change q ((c*c) • ((1 : Matrix (ι × ι) (ι × ι) R) a b)) = _
      rw [smul_eq_mul, map_mul, map_mul, hc', one_mul, one_mul]
      exact congrArg (fun M : Matrix (ι × ι) (ι × ι) (R ⧸ I) => M a b)
        (map_one q.mapMatrix)
    unfold T
    rw [map_add, map_sub, unit, red, sub_add_cancel]
  have det : IsUnit (T.map φ).det := by
    apply isUnit_iff_ne_zero.mpr
    change (φ.mapMatrix T).det ≠ 0
    rw [← φ.map_det, ← map_zero φ]
    intro h
    have bad : q T.det = 0 := (congrArg q (inj h)).trans (map_zero q)
    rw [q.map_det, one, Matrix.det_one] at bad
    exact one_ne_zero bad
  have kill : A * T = A * L * N := by
    unfold T
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      ← Matrix.mul_assoc A A, sq, Matrix.smul_mul, sq, smul_smul, sub_self,
      zero_add, Matrix.mul_assoc]
  rw [← Matrix.rank_mul_eq_left_of_isUnit_det (T.map φ) (A.map φ) det,
      ← Matrix.map_mul, kill, Matrix.map_mul]
  exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_le_card_width _)

end
end CyclicWH

#print axioms CyclicWH.sum_swap_fixed
#print axioms CyclicWH.swap_scaled_rank

end

-- Source PhaseRing
section

/-! A direct determinant proof of the required nonunit condition for
the subring generated by finite phases. No algebraic-number-theory axiom
or unramifiedness condition is involved. -/

namespace CyclicWH
open Matrix
noncomputable section

variable {J K : Type*} [Fintype J] [Field K]

/-- Every element acts on the column of phases by an integral matrix. -/
def phaseRing (u : J → K) : Subring K where
  carrier := {x | ∃ M : Matrix J J ℤ, (M.map (Int.castRingHom K)) *ᵥ u = x • u}
  zero_mem' := by
    refine ⟨0, ?_⟩
    rw [Matrix.map_zero _ (map_zero _), zero_mulVec, zero_smul]
  one_mem' := by
    classical
    refine ⟨1, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, one_smul]
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨M+N, ?_⟩
    rw [Matrix.map_add _ (map_add _), add_mulVec, hM, hN, add_smul]
  neg_mem' := by
    rintro a ⟨M,hM⟩
    refine ⟨-M, ?_⟩
    have e : (-M).map (Int.castRingHom K) = -(M.map (Int.castRingHom K)) := by
      ext i j
      simp
    rw [e, neg_mulVec, hM, neg_smul]
  mul_mem' := by
    rintro a b ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨M*N, ?_⟩
    rw [Matrix.map_mul, ← mulVec_mulVec, hN, mulVec_smul, hM, smul_smul, mul_comm b]

theorem phase_mem (u : J → K) (x : K) (shift : J → J)
    (hx : ∀ i, u (shift i) = x * u i) : x ∈ phaseRing u := by
  classical
  refine ⟨Matrix.of (fun i j => if shift i = j then (1:ℤ) else 0), ?_⟩
  ext i
  simp [mulVec, dotProduct, ite_mul, hx]

private theorem image [DecidableEq J] (M : Matrix J J ℤ) {S : Type*}
    [CommRing S] (f : ℤ →+* S) :
    f.mapMatrix (1 - (2:ℤ) • M) = 1 - (2:S) • (M.map f) := by
  rw [map_sub, map_one]
  congr 1
  ext i j
  change f ((2:ℤ) * M i j) = (2:S) * f (M i j)
  rw [map_mul, map_ofNat]

theorem phase_two_nonunit [CharZero K] (u : J → K) (hu : u ≠ 0) :
    ¬ IsUnit (2 : phaseRing u) := by
  classical
  intro h
  obtain ⟨x, hx⟩ := isUnit_iff_exists_inv.mp h
  have two : (2:K) * x.val = 1 := by
    simpa using congrArg (fun y : phaseRing u => y.val) hx
  obtain ⟨M,hM⟩ := x.property
  let T : Matrix J J ℤ := 1 - (2:ℤ) • M
  have det : T.det ≠ 0 := by
    intro bad
    have t := congrArg (Int.castRingHom (ZMod 2)) bad
    have zz : (2 : ZMod 2) = 0 := by decide
    unfold T at t
    rw [RingHom.map_det, image, zz, zero_smul, sub_zero, det_one, map_zero] at t
    exact one_ne_zero t
  have nz : ((Int.castRingHom K).mapMatrix T).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (T.det : K) ≠ 0
    exact_mod_cast det
  apply hu
  apply Matrix.eq_zero_of_mulVec_eq_zero nz
  unfold T
  rw [image, sub_mulVec, one_mulVec, smul_mulVec, hM, smul_smul, two, one_smul, sub_self]

end
end CyclicWH

#print axioms CyclicWH.phase_mem
#print axioms CyclicWH.phase_two_nonunit

end

-- Source OddSymbol
section

/-! Half-turn invariance and parity of the integral coefficient numerator.
There is no cyclicity, primality, or generation condition on the labels. -/
namespace CyclicWH
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]

def squareConv (g : G → ℤ) (w : G) : ℤ := ∑ x, g x * g (w - x)

theorem frobenius_conv (dbl : Function.Injective (fun w : G => w+w))
    (g : G → ℤ) (w : G) :
    (squareConv g (w+w) : ZMod 2) = ((g w : ZMod 2)) ^ 2 := by
  classical
  let t (a : G) := w+w-a
  let f (a : G) := (g a : ZMod 2) * (g (t a) : ZMod 2)
  have ht (a : G) : t (t a) = a := sub_sub_cancel _ _
  have hw : t w = w := add_sub_cancel_right _ _
  have ne (a : G) (ha : a ≠ w) : t a ≠ a := by
    intro h
    exact ha (dbl (sub_eq_iff_eq_add.mp h).symm)
  have off : ∑ a, (if a = w then 0 else f a) = 0 := by
    refine Finset.sum_involution (fun a _ => t a) ?_ ?_ ?_ ?_
    · intro a _
      have sym : f (t a) = f a := by unfold f; rw [ht, mul_comm]
      by_cases h : a = w
      · simp [h, hw]
      · have na : t a ≠ w := fun e => h ((ht a).symm.trans ((congrArg t e).trans hw))
        rw [if_neg h, if_neg na, sym, ← two_mul, show (2:ZMod 2) = 0 by decide, zero_mul]
    · intro a _ hn
      exact ne a (by rintro rfl; simp at hn)
    · intros
      exact mem_univ _
    · intro a _
      exact ht a
  unfold squareConv
  rw [Int.cast_sum]
  simp only [Int.cast_mul]
  change ∑ a, f a = _
  calc
    _ = ∑ a, ((if a = w then f a else 0) + (if a = w then 0 else f a)) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = w <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib, off]
      simp [f, hw, pow_two]

theorem even_symbol (dbl : Function.Injective (fun w : G => w+w))
    (g : G → ℤ) (ter : ∀ w, g w ≠ 0 → (g w)^2 = 1)
    (d : ℤ) (hd : Odd d)
    (on : ∀ w, g w ≠ 0 → squareConv g w = d) :
    ∀ w, (2:ℤ) ∣ d * (g w)^2 - squareConv g w := by
  have two : (2:ZMod 2) = 0 := by decide
  have one : (d : ZMod 2) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, two, zero_mul, zero_add, Int.cast_one]
  have z (w : G) (h : g w = 0) : g (w+w) = 0 := by
    by_contra ht
    have e := frobenius_conv dbl g w
    rw [on _ ht, one, h, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] at e
    exact one_ne_zero e
  let shift (p : {w // g w = 0}) : {w // g w = 0} := ⟨p.val+p.val, z _ p.property⟩
  have inj : Function.Injective shift := by
    intro a b eq
    exact Subtype.ext (dbl (congrArg Subtype.val eq))
  intro w
  by_cases h : g w = 0
  · obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj ⟨w,h⟩
    have he : v.val + v.val = w := congrArg Subtype.val hv
    have fl := frobenius_conv dbl g v.val
    rw [he, v.property, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] at fl
    have r := (ZMod.intCast_zmod_eq_zero_iff_dvd (squareConv g w) 2).mp fl
    simp [h, Nat.cast_ofNat] at r ⊢
    exact r
  · rw [ter w h, mul_one, on w h, sub_self]
    exact dvd_zero _

end CyclicWH
#print axioms CyclicWH.frobenius_conv
#print axioms CyclicWH.even_symbol

end

-- Source OddProjection
section

namespace CyclicWH
open Matrix
noncomputable section

variable {ι J G K : Type*} [Fintype ι] [Fintype J] [Fintype G] [AddCommGroup G]
  [Field K] [CharZero K]

omit [CharZero K] in
theorem trace_projector (P : Matrix ι ι K) (hp : P * P = P) :
    P.trace = (P.rank : K) := by
  classical
  let Q := P.toLin'
  have sq : Q.comp Q = Q := by
    unfold Q
    rw [← Matrix.toLin'_mul, hp]
  have restrict : Q.rangeRestrict.comp (LinearMap.range Q).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨x, ⟨y, rfl⟩⟩ := x
    exact LinearMap.congr_fun sq y
  have ht := congrArg (LinearMap.trace K (LinearMap.range Q)) restrict
  rw [LinearMap.trace_id, LinearMap.trace_comp_comm' (LinearMap.range Q).subtype Q.rangeRestrict] at ht
  change LinearMap.trace K _ P.toLin' = _ at ht
  rw [Matrix.trace_toLin'_eq] at ht
  exact ht

theorem integral_swap_rank (R : Subring K) (nr : ¬IsUnit (2 : R))
    (P : Matrix (ι × ι) (ι × ι) K) (sq : P * P = P)
    (rs : ∀ i j b, P (i,j) b = P (j,i) b)
    (cs : ∀ b i j, P b (i,j) = P b (j,i))
    (m : ℕ) (hm : Odd m) (hm0 : m ≠ 0)
    (h : ∀ a b, (m : K) * P a b ∈ R) :
    P.rank ≤ Fintype.card ι := by
  classical
  let φ : R →+* K := R.subtype
  have inj : Function.Injective φ := fun _ _ he => Subtype.ext he
  let A : Matrix (ι × ι) (ι × ι) R := Matrix.of fun a b => ⟨_,h a b⟩
  have im : A.map φ = (m:K) • P := rfl
  have hr : ∀ i j b, A (i,j) b = A (j,i) b := by
    intro i j b
    apply inj
    exact congrArg ((m:K) * ·) (rs i j b)
  have hc : ∀ b i j, A b (i,j) = A b (j,i) := by
    intro b i j
    apply inj
    exact congrArg ((m:K) * ·) (cs b i j)
  have ha : A * A = (m:R) • A := by
    have e : (A*A).map φ = ((m:R) • A).map φ := by
      rw [Matrix.map_mul, im, Matrix.smul_mul, Matrix.mul_smul, sq]
      ext i j
      change (m:K) * ((m:K) * P i j) = φ ((m:R) * A i j)
      rw [map_mul, map_natCast]
      rfl
    apply Matrix.ext
    intro i j
    apply inj
    exact congrArg (fun M => M i j) e
  have ho : ∃ t : R, (m:R) = 1 + 2*t := by
    obtain ⟨k, hk⟩ := hm
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring
  have bound := swap_scaled_rank φ inj nr (m:R) ho A hr hc ha
  have nz : (m:K) ≠ 0 := by exact_mod_cast hm0
  have back : A.map φ * ((m:K)⁻¹ • 1) = P := by
    rw [im, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ nz, one_smul]
  rw [← back]
  exact le_trans (rank_mul_le_left _ _) bound

omit [AddCommGroup G] in
theorem half_sum_mem (R : Subring K) (δ : G → K)
    (hd : ∀ w, δ w ∈ R) (n : G → ℤ)
    (even : ∀ w, (2:ℤ) ∣ n w)
    (a : K) (h : 2*a = ∑ w, (n w:K) * δ w) : a ∈ R := by
  choose b hb using even
  have he : a = ∑ w, (b w:K) * δ w := by
    apply mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hb]
    push_cast
    rw [mul_assoc]
  rw [he]
  exact R.sum_mem (fun i _ => R.mul_mem (intCast_mem R _) (hd i))
/-- The arithmetic and rank end of the odd-dimensional obstruction.
The hypotheses are the tensor projector and symbol identities, not a
claim that those identities have been formally extracted from a SIC. -/
theorem odd_no_projector (d : ℕ) (hd : Odd d) (big : 3 < d)
    (card : Fintype.card ι = d)
    (u : J → K) (hu : u ≠ 0)
    (dbl : Function.Injective (fun w : G => w+w))
    (g : G → ℤ) (ter : ∀ w, g w ≠ 0 → (g w)^2 = 1)
    (on : ∀ w, g w ≠ 0 → squareConv g w = d)
    (Δ : G → ι × ι → ι × ι → K)
    (phase : ∀ w a b, Δ w a b = 0 ∨ ∃ shift : J → J, ∀ i, u (shift i) = Δ w a b * u i)
    (P : Matrix (ι × ι) (ι × ι) K) (sq : P * P = P)
    (rs : ∀ i j b, P (i,j) b = P (j,i) b)
    (cs : ∀ b i j, P b (i,j) = P b (j,i))
    (trace : 4 * P.trace = ((d*(d+1):ℕ):K))
    (coeff : ∀ a b, 2 * (((d^2:ℕ):K) * P a b) =
      ∑ w, (((d:ℤ) * (g w)^2 - squareConv g w : ℤ) : K) * Δ w a b) :
    False := by
  have ho : Odd (d:ℤ) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by rw [hk]; push_cast; rfl⟩
  have ev := even_symbol dbl g ter d ho on
  have hP : ∀ a b, ((d^2:ℕ):K) * P a b ∈ phaseRing u := by
    intro a b
    refine half_sum_mem (phaseRing u) (fun w => Δ w a b) ?_ _ ev _ (coeff a b)
    intro w
    change Δ w a b ∈ phaseRing u
    rcases phase w a b with h | ⟨t, ht⟩
    · rw [h]
      exact (phaseRing u).zero_mem
    · exact phase_mem u _ t ht
  have hr := integral_swap_rank (phaseRing u) (phase_two_nonunit u hu) P sq rs cs
    (d^2) hd.pow (pow_ne_zero _ (by omega)) hP
  rw [card] at hr
  rw [trace_projector P sq] at trace
  have hnum : 4 * P.rank = d*(d+1) := by exact_mod_cast trace
  have high : d * 4 < d * (d+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

end
end CyclicWH

#print axioms CyclicWH.trace_projector
#print axioms CyclicWH.integral_swap_rank
#print axioms CyclicWH.half_sum_mem
#print axioms CyclicWH.odd_no_projector

end

-- Source WH10Even
section

/-! The even obstruction on the actual range of the tensor orbit sum.
The two commuting actions are constructed on the entire tensor product,
without any dimension or invariance assumptions on the orbit span. -/

namespace WH10
open Finset Complex Audit09 Matrix
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d]

abbrev TensorSpace (d : ℕ) := Label d → ℂ

def X2 (d : ℕ) : TensorSpace d →ₗ[ℂ] TensorSpace d where
  toFun x i := x (i-(1,1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Z2 (d : ℕ) : TensorSpace d →ₗ[ℂ] TensorSpace d where
  toFun x i := χ (i.1+i.2) * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' a x := by funext i; exact mul_left_comm _ a _

omit [NeZero d] in
theorem Xinj : Function.Injective (X2 d) := by
  intro x y he
  funext i
  have e : x (i+(1,1)-(1,1)) = y (i+(1,1)-(1,1)) := congrFun he (i+(1,1))
  simpa only [add_sub_cancel_right] using e

omit [NeZero d] in
theorem Zinj : Function.Injective (Z2 d) := by
  intro x y he
  funext i
  exact mul_left_cancel₀ (χne (i.1+i.2)) (congrFun he i)

theorem tensorComm :
    (Z2 d).comp (X2 d) = (root d ^ 2) • ((X2 d).comp (Z2 d)) := by
  apply LinearMap.ext
  intro x
  funext i
  change χ (i.1+i.2) * x (i-(1,1)) =
    root d ^ 2 * (χ (i.1-1+(i.2-1)) * x (i-(1,1)))
  rw [← mul_assoc, ← χone, sq, ← χadd, ← χadd]
  rw [show (1:ZMod d)+1+(i.1-1+(i.2-1)) = i.1+i.2 from by ring]

theorem translate (x : Vec d) (i j : Label d) :
    P d (orb x) (i-(1,1)) (j-(1,1)) = P d (orb x) i j := by
  have shiftPair (t k : Label d) : pair (orb x) (orb x) t (k-(1,1)) =
      pair (orb x) (orb x) (t+(1,0)) k := by
    simp only [pair, orb, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero,
      sub_sub, add_comm (1:ZMod d)]
  simp only [P, Q, outer, Matrix.of_apply, shiftPair]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight (1,0))
  intro t
  rfl

omit [NeZero d] in
theorem supportDelta (i j w : Label d) :
    Δ w i j = 0 ∨ i.1+i.2 = j.1+j.2 := by
  by_cases a : i.1-w.1=j.1
  · by_cases b : j.2-w.1=i.2
    · right
      rw [← a, ← b]
      ring
    · simp [Δ, D, b]
  · simp [Δ, D, a]

theorem clock (x : Vec d) (i j : Label d) :
    χ (i.1+i.2) * P d (orb x) i j = P d (orb x) i j * χ (j.1+j.2) := by
  by_cases h : i.1+i.2 = j.1+j.2
  · rw [h, mul_comm]
  have z (w : Label d) := (supportDelta i j w).resolve_right h
  simp [P, qSymbol, z]

theorem divisible (x : Vec d) : d ∣ 2 * (P d (orb x)).rank := by
  apply CyclicWH.invariant_rank (primitive d) (P d (orb x)).toLin' (X2 d) (Z2 d)
      Xinj Zinj tensorComm
  · apply LinearMap.ext
    intro y
    funext i
    change (∑ j, P d (orb x) (i-(1,1)) j * y j) =
      (∑ j, P d (orb x) i j * y (j-(1,1)))
    symm
    apply Fintype.sum_bijective (fun j : Label d => j-(1,1))
      (Equiv.subRight (1,1)).bijective
    intro j
    rw [translate]
  · apply LinearMap.ext
    intro y
    funext i
    change χ (i.1+i.2) * (∑ j, P d (orb x) i j * y j) =
      ∑ j, P d (orb x) i j * (χ (j.1+j.2) * y j)
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, clock, mul_assoc]

theorem evenExclusion (hd : Even d) (x : Vec d)
    (sq : P d (orb x)*P d (orb x) = P d (orb x))
    (trace : 4*(P d (orb x)).trace = ((d*(d+1):ℕ):ℂ)) : False := by
  obtain ⟨k,hk⟩ := divisible x
  rw [CyclicWH.trace_projector _ sq] at trace
  have rank : 4*(P d (orb x)).rank = d*(d+1) := by exact_mod_cast trace
  have eq : d*(2*k) = d*(d+1) := by
    calc
      _ = 2*(d*k) := by ring
      _ = 2*(2*(P d (orb x)).rank) := by rw [← hk]
      _ = _ := by rw [← rank]; ring
  have parity := Nat.eq_of_mul_eq_mul_left (NeZero.pos d) eq
  obtain ⟨a,ha⟩ := hd
  omega

end
end WH10

#print axioms WH10.tensorComm
#print axioms WH10.divisible
#print axioms WH10.evenExclusion

end

-- Source WH10Rigidity
section

/-! Composition of the physical jet and both arithmetic obstructions.
The only dimension restriction is d > 1, d ≠ 3. No rank data,
arithmeticity or isolation is imposed. -/

namespace WH10
open Finset Complex Audit09 Audit09Jet CyclicWH
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x z : Vec d}

theorem intConv (a : Label d → ℤ) (b : Label d → ℂ) (ab : ∀ i, (a i:ℂ) = b i)
    (i : Label d) : (squareConv a i : ℂ) = conv b b i := by
  simp only [squareConv, conv, Int.cast_sum, Int.cast_mul, ab]

theorem Fid.noSupport (h : Fid x) (t : Tangent x z) (big : 1 < d) (ne : d ≠ 3)
    (supp : Support (H x z) (M x z)) : False := by
  have raw := h.raw t.horiz t.unit
  have cv := h.covariance t.horiz t.unit
  have idem := cv.idempotent raw (dr d) supp
  have tr : 4*(P d (orb (plus x z))).trace = ((d*(d+1):ℕ):ℂ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ofReal_natCast]
      using cv.trace raw (dr d)
  rcases Nat.even_or_odd d with e|o
  · exact evenExclusion e _ idem tr
  have high : 3 < d := by
    obtain ⟨k,hk⟩ := o
    omega
  obtain ⟨a,ha,ter⟩ := supp.integers
  have cm := intConv a _ ha
  have on (w : Label d) (nz : a w ≠ 0) : squareConv a w = (d:ℤ) := by
    have ng : g (H x z) w ≠ 0 := by rw [← ha]; exact_mod_cast nz
    have eq := (cm w).trans ((raw.moments t.lin).convOn supp (fourier d) w ng)
    rw [ofReal_natCast] at eq
    exact_mod_cast eq
  have character : (χ : ZMod d → ℂ) ≠ 0 := fun p => χne 0 (congrFun p 0)
  refine odd_no_projector d o high (ZMod.card d) χ character (doubleInjective o) a ter on
      Δ tensorPhases _ idem ?_ ?_ tr ?_
  · intro i j b
    exact congrArg (scale d * ·) (Q.rows (orb (plus x z)) (j,i) b)
  · intro b i j
    exact congrArg (scale d * ·) (Q.cols (orb (plus x z)) b (j,i))
  · intro i j
    have e := cv.coefficient raw (dr d) t.lin supp (fourier d) i j
    simpa only [Nat.cast_pow, ofReal_natCast, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_pow, ha, cm, s] using e

theorem Fid.squares (h : Fid x) (t : Tangent x z) :
    ((d:ℝ)+1) * (∑ i, T x z i * Quad x z i) =
    ∑ i, (((M x z i).re - 1 + 2*(H x z i).im^2)^2 +
      (2*((H x z i).re * (H x z i).im))^2) := by
  have raw := h.raw t.horiz t.unit
  have m : Moments d ker (H x z) (M x z) := raw.moments t.lin
  obtain ⟨ta,na,mass⟩ := m.reals
  obtain ⟨sf,_,sga⟩ := m.sines
  have orth := cross (sineK ker) m.kernel.skew (fun i => (H x z i).re)
    (fun i => (H x z i).im) (fun i => (M x z i).re) sf sga
  have o := obstruction d (fun i => (M x z i).re) (fun i => (H x z i).re)
    (fun i => (H x z i).im) (fun _ => 0) m.card ta na mass orth (by simp)
  simp only [zero_add] at o
  rw [← o, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, Quad, raw.quadratic t.lin]
  rfl

theorem Fid.strict (h : Fid x) (t : Tangent x z) (big : 1 < d) (ne : d ≠ 3) :
    0 < ∑ i, T x z i * Quad x z i := by
  have nz : (∑ i, T x z i * Quad x z i) ≠ 0 :=
    fun e => h.noSupport t big ne (h.support t e)
  have nn : 0 ≤ ((d:ℝ)+1)*(∑ i, T x z i * Quad x z i) := by
    rw [h.squares t]
    exact sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right nn (by positivity)) nz.symm

/-- Formal second-order rigidity for a unit horizontal velocity and an unrestricted
horizontal correction. The coefficients refer to the unweighted squared overlaps. -/
theorem Fid.noSecondOrder (h : Fid x) (t : Tangent x z) (big : 1 < d) (ne : d ≠ 3)
    (b : Vec d) (v : ip x b = 0) (corr : ∀ i, Lin x b i + Quad x z i = 0) : False := by
  exact h.noSupport t big ne
    ((h.raw t.horiz t.unit).corrected t.lin (h.direction t.horiz b v) corr)

end
end WH10

#print axioms WH10.Fid.noSupport
#print axioms WH10.Fid.squares
#print axioms WH10.Fid.strict
#print axioms WH10.Fid.noSecondOrder

end

-- Source WH10Chart
section

/-! Exact chart polynomials, with no Taylor remainder or selection of a solution curve. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate Topology
noncomputable section

variable {d : ℕ} [NeZero d]

def mass (x : Vec d) : ℝ := ∑ i, normSq (x i)

theorem mass_ip (x : Vec d) : (mass x : ℂ) = ip x x := by
  simp only [mass, ofReal_sum, normSq_eq_conj_mul_self, ip]

theorem mass_nn (x : Vec d) : 0 ≤ mass x := sum_nonneg (fun _ _ => normSq_nonneg _)

theorem mass_eq_zero (x : Vec d) : mass x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact normSq_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => normSq_nonneg (x j))).mp h i (mem_univ i))
  · rintro rfl
    simp [mass]

theorem ip_scale (x y : Vec d) (a b : ℂ) :
    ip (a • x) (b • y) = (conj a * b) * ip x y := by
  simpa only [A_zero] using A_scale x y a b 0

theorem A_line (x z : Vec d) (t : ℝ) (i : Label d) :
    A (x + (t:ℂ) • z) (x + (t:ℂ) • z) i =
      A x x i + t * (A x z i + A z x i) + (t:ℂ)^2 * A z z i := by
  have e := A_left x z ((1:ℂ) • x + (t:ℂ) • z) 1 t i
  rw [A_right x, A_right z] at e
  simp only [one_smul, map_one, conj_ofReal] at e
  rw [e]
  ring

theorem ip_line {x z : Vec d} (n : ip x x = 1) (o : ip x z = 0) (m : ip z z = 1)
    (t : ℝ) : ip (x + (t:ℂ) • z) (x + (t:ℂ) • z) = 1+(t:ℂ)^2 := by
  rw [← A_zero, A_line, A_zero, A_zero, A_zero, A_zero, n, o, flip_zero o, m]
  ring

/-- Order-two part after division by t², extended to t=0. -/
def R (x z : Vec d) (t : ℝ) (i : Label d) : ℝ :=
  Quad x z i + t * (2 * ((A z z i * conj (A x z i + A z x i)).re)
    + t * (normSq (A z z i) - normSq (A x x i)))

def G (x z : Vec d) (t : ℝ) (i : Label d) : ℝ := Lin x z i + t * R x z t i

def err (x z : Vec d) (t : ℝ) (i : Label d) : ℝ :=
  normSq (A (x+(t:ℂ) • z) (x+(t:ℂ) • z) i) - (1+t^2)^2 * normSq (A x x i)

theorem err_poly (x z : Vec d) (t : ℝ) (i : Label d) :
    err x z t i = t * G x z t i := by
  rw [err, A_line]
  simp only [G, R, Lin, Quad, linearCoeff, quadCoeff, normSq_apply, sq, add_re, add_im,
    sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  ring

theorem R0 (x z : Vec d) (i : Label d) : R x z 0 i = Quad x z i := by simp [R]
theorem G0 (x z : Vec d) (i : Label d) : G x z 0 i = Lin x z i := by simp [G]

variable {x y z : Vec d}

theorem Fid.match (h : Fid x) (u : Fid y) (i : Label d) :
    normSq (A y y i) = normSq (A x x i) := by
  apply ofReal_injective
  apply mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero d : (d:ℂ)+1 ≠ 0)
  rw [← mul_conj, ← mul_conj, u.sic, h.sic]

theorem Fid.chartZero (h : Fid x) (u : Fid y) (o : ip x z = 0) (n : ip z z = 1)
    (a : ℂ) (t : ℝ) (eq : x + (t:ℂ) • z = a • y) (i : Label d) :
    err x z t i = 0 := by
  have m := ip_line h.unit o n t
  rw [eq, ip_scale, u.unit, mul_one] at m
  rw [err, eq, A_scale, m, normSq_mul, h.match u, ← ofReal_pow, ← ofReal_one,
      ← ofReal_add, normSq_ofReal, ← sq, sub_self]

section Continuity

variable {B : Type*} [TopologicalSpace B]

theorem contIP {v w : B → Vec d} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun b => ip (v b) (w b)) := by
  unfold ip
  apply continuous_finset_sum
  intro i _
  exact (continuous_conj.comp ((continuous_apply i).comp hv)).mul ((continuous_apply i).comp hw)

theorem contA {v w : B → Vec d} (hv : Continuous v) (hw : Continuous w) (i : Label d) :
    Continuous (fun b => A (v b) (w b) i) := by
  apply contIP hv
  apply continuous_pi
  intro j
  exact continuous_const.mul ((continuous_apply (j-i.1)).comp hw)

theorem contMass : Continuous (mass (d:=d)) := by
  unfold mass
  apply continuous_finset_sum
  intro i _
  exact continuous_normSq.comp (continuous_apply i)

theorem contLin {v : B → Vec d} (hv : Continuous v) (x : Vec d) (i : Label d) :
    Continuous (fun b => Lin x (v b) i) := by
  exact continuous_const.mul (continuous_re.comp (((contA continuous_const hv i).add
    (contA hv continuous_const i)).mul continuous_const))

theorem contQuad {v : B → Vec d} (hv : Continuous v) (x : Vec d) (i : Label d) :
    Continuous (fun b => Quad x (v b) i) := by
  exact (continuous_normSq.comp ((contA continuous_const hv i).add
    (contA hv continuous_const i))).add (continuous_const.mul
    (continuous_re.comp (((contA hv hv i).sub continuous_const).mul continuous_const)))

theorem contR {v : B → Vec d} {t : B → ℝ} (hv : Continuous v) (ht : Continuous t)
    (x : Vec d) (i : Label d) : Continuous (fun b => R x (v b) (t b) i) := by
  exact (contQuad hv x i).add (ht.mul ((continuous_const.mul
    (continuous_re.comp ((contA hv hv i).mul (continuous_conj.comp
      ((contA continuous_const hv i).add (contA hv continuous_const i)))))).add
    (ht.mul ((continuous_normSq.comp (contA hv hv i)).sub continuous_const))))

theorem contG {v : B → Vec d} {t : B → ℝ} (hv : Continuous v) (ht : Continuous t)
    (x : Vec d) (i : Label d) : Continuous (fun b => G x (v b) (t b) i) :=
  (contLin hv x i).add (ht.mul (contR hv ht x i))

end Continuity
end
end WH10

#print axioms WH10.err_poly
#print axioms WH10.Fid.chartZero
#print axioms WH10.contR
#print axioms WH10.contG

end

-- Source WH10Local
section

/-! Compactness and the local quadratic residual estimate. The dual test is
retained for every fixed unit tangent before taking the limit. No implicit
function theorem, curve selection, or nonsingular Jacobian is required. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate Topology
noncomputable section

variable {d : ℕ} [NeZero d] {x z : Vec d}

theorem compactUnit (d : ℕ) [NeZero d] : IsCompact {z : Vec d | ip z z = 1} := by
  apply (isCompact_closedBall (0 : Vec d) 1).of_isClosed_subset
  · exact isClosed_eq (contIP continuous_id continuous_id) continuous_const
  intro z h
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have m : mass z = 1 := by
    apply ofReal_injective
    rw [mass_ip, ofReal_one]
    exact h
  rw [Complex.norm_def, Real.sqrt_le_iff, one_pow]
  exact ⟨by norm_num, (single_le_sum (f:=fun i => normSq (z i))
    (fun j _ => normSq_nonneg (z j)) (mem_univ i)).trans_eq m⟩

theorem compactFid (d : ℕ) [NeZero d] : IsCompact {z : Vec d | Fid z} := by
  have sic : IsClosed {z : Vec d | ∀ i, ((d:ℂ)+1)*(A z z i * conj (A z z i)) = C d i} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (continuous_const.mul
      ((contA continuous_id continuous_id i).mul
      (continuous_conj.comp (contA continuous_id continuous_id i)))) continuous_const
  have eq : {z : Vec d | Fid z} =
      {z : Vec d | ip z z = 1} ∩
      {z : Vec d | ∀ i, ((d:ℂ)+1)*(A z z i * conj (A z z i)) = C d i} := by
    ext z
    exact ⟨fun h => ⟨h.unit,h.sic⟩, fun h => ⟨h.1,h.2⟩⟩
  rw [eq]
  exact (compactUnit d).inter_right sic

def dirs (x : Vec d) := {z : Vec d | ip z z = 1 ∧ ip x z = 0}

theorem compactDirs (x : Vec d) : IsCompact (dirs x) := by
  exact (compactUnit d).inter_right (isClosed_eq (contIP continuous_const continuous_id)
      continuous_const)

abbrev Data (x : Vec d) := (ℝ × ℝ) × (dirs x : Set (Vec d))

/-- The first coordinate is a hypothetical bound, the second is the radius.
Using the same direction in both clauses is essential. -/
def bad (x : Vec d) : Set (Data x) :=
  {p | ∀ i, |G x p.2.val p.1.2 i| ≤ p.1.1 * p.1.2} ∩
  {p | ∀ y : {y // Tangent x y},
    |∑ i, T x y.val i * R x p.2.val p.1.2 i| ≤ p.1.1 * ∑ i, |T x y.val i|}

theorem closedBad (x : Vec d) : IsClosed (bad x) := by
  have v : Continuous (fun p : Data x => p.2.val) := continuous_subtype_val.comp continuous_snd
  have t : Continuous (fun p : Data x => p.1.2) := continuous_snd.comp continuous_fst
  have c : Continuous (fun p : Data x => p.1.1) := continuous_fst.comp continuous_fst
  apply IsClosed.inter
  · rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le (contG v t x i).abs (c.mul t)
  · rw [Set.setOf_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_le _ (c.mul continuous_const)
    apply Continuous.abs
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (contR v t x i)

theorem closedBounds (x : Vec d) : IsClosed (Prod.fst '' bad x) := by
  letI : CompactSpace (dirs x) := isCompact_iff_compactSpace.mp (compactDirs x)
  exact isClosedMap_fst_of_compactSpace _ (closedBad x)

theorem Fid.excludeZero (h : Fid x) (big : 1 < d) (ne : d ≠ 3) :
    ((0:ℝ), (0:ℝ)) ∉ Prod.fst '' bad x := by
  rintro ⟨⟨⟨c,t⟩, z⟩, ⟨l,q⟩, e⟩
  change (c,t) = ((0:ℝ),(0:ℝ)) at e
  cases e
  have tang : Tangent x z.val := by
    refine ⟨z.property.2, z.property.1, ?_⟩
    intro i
    simpa only [G0, zero_mul, abs_nonpos_iff] using l i
  have zero : (∑ i, T x z.val i * Quad x z.val i) = 0 := by
    simpa only [R0, zero_mul, abs_nonpos_iff] using q ⟨z.val,tang⟩
  exact (h.strict tang big ne).ne' zero

theorem Fid.passTest (h : Fid x) (z : dirs x) (c t : ℝ) (ht : 0 < t)
    (small : ∀ i, |G x z.val t i| ≤ c * t) : ((c,t),z) ∈ bad x := by
  refine ⟨small, ?_⟩
  intro y
  have eq : (∑ i, T x y.val i * G x z.val t i) =
      t * ∑ i, T x y.val i * R x z.val t i := by
    simp only [G, mul_add, sum_add_distrib, h.normal y.property z.val z.property.2,
      zero_add, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  change |∑ i, T x y.val i * R x z.val t i| ≤ c * ∑ i, |T x y.val i|
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = |∑ i, T x y.val i * G x z.val t i| := by rw [eq, abs_mul, abs_of_pos ht]
    _ ≤ ∑ i, |T x y.val i * G x z.val t i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |T x y.val i| * (c*t) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (small i) (abs_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

/-- A uniform positive quadratic lower bound on the unnormalized polynomial
residual, in all unit horizontal directions at this fiducial. -/
theorem Fid.quadraticBound (h : Fid x) (big : 1 < d) (ne : d ≠ 3) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ z : dirs x, ∀ t : ℝ, 0 < t → t < ε →
      ∃ i, c*t^2 < |err x z.val t i| := by
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp (closedBounds x).isOpen_compl (0,0)
    (h.excludeZero big ne)
  have hc : 0 < ε/2 := by positivity
  refine ⟨ε/2, ε, hc, pos, ?_⟩
  intro z t ht lt
  have near : (ε/2,t) ∈ Metric.ball ((0:ℝ),(0:ℝ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, abs_of_pos hc, abs_of_pos ht, max_lt_iff]
    exact ⟨by linarith,lt⟩
  by_contra! small
  apply ball near
  refine ⟨((ε/2,t),z),h.passTest z (ε/2) t ht ?_,rfl⟩
  intro i
  apply le_of_mul_le_mul_left _ ht
  have e := small i
  rw [err_poly, abs_mul, abs_of_pos ht] at e
  exact e.trans_eq (by ring)

end
end WH10

#print axioms WH10.compactFid
#print axioms WH10.Fid.excludeZero
#print axioms WH10.Fid.passTest
#print axioms WH10.Fid.quadraticBound

end

-- Source WH10Finite
section

/-! Compactness gives a finite set of actual complex one-dimensional subspaces
for every d ≠ 3, with no quotient by any finite symmetry group. -/

namespace WH10
open Finset Complex Audit09 Filter
open scoped ComplexConjugate Topology
noncomputable section

variable {d : ℕ} [NeZero d] {x y : Vec d}

def line (x : Vec d) := Submodule.span ℂ ({x} : Set (Vec d))
def fidLines (d : ℕ) [NeZero d] := line '' {x : Vec d | Fid x}

omit [NeZero d] in
theorem line_smul (x : Vec d) (a : ℂ) (ha : a ≠ 0) : line (a • x) = line x :=
  Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ha) x

theorem Fid.nonzero (h : Fid x) : x ≠ 0 := by
  intro ex
  have n := h.unit
  simp [ip, ex] at n

def chart (x y : Vec d) := (ip x y)⁻¹ • y - x

theorem Fid.chartOrigin (h : Fid x) : chart x x = 0 := by
  rw [chart, h.unit, inv_one, one_smul, sub_self]

theorem Fid.chartHoriz (h : Fid x) (nz : ip x y ≠ 0) : ip x (chart x y) = 0 := by
  have eq := A_right x y x (ip x y)⁻¹ (-1) 0
  simp only [A_zero, neg_one_smul, ← sub_eq_add_neg, h.unit,
    inv_mul_cancel₀ nz, mul_one, sub_self] at eq
  exact eq

theorem polar (x v : Vec d) (h : ip x v = 0) (nz : v ≠ 0) :
    ∃ z : dirs x, 0 < Real.sqrt (mass v) ∧ v = (Real.sqrt (mass v) : ℂ) • z.val := by
  let t := Real.sqrt (mass v)
  have ht : 0 < t := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (mass_nn v) (Ne.symm (mt (mass_eq_zero v).mp nz)))
  have tc : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have sq : (t:ℂ)^2 = ip v v := by
    rw [← ofReal_pow, Real.sq_sqrt (mass_nn v), mass_ip]
  let z : Vec d := (t:ℂ)⁻¹ • v
  have n : ip z z = 1 := by
    unfold z
    rw [ip_scale, ← sq, map_inv₀, conj_ofReal, ← pow_two, inv_pow, inv_mul_cancel₀
      (pow_ne_zero _ tc)]
  have o : ip x z = 0 := by
    simpa only [one_smul, h, mul_zero] using ip_scale x v 1 (t:ℂ)⁻¹
  refine ⟨⟨z,n,o⟩,ht,?_⟩
  change v = (t:ℂ) • ((t:ℂ)⁻¹ • v)
  rw [smul_smul, mul_inv_cancel₀ tc, one_smul]

theorem Fid.chartSmall (h : Fid x) (big : 1 < d) (ne : d ≠ 3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y, Fid y → ip x y ≠ 0 →
       Real.sqrt (mass (chart x y)) < ε → line y = line x := by
  obtain ⟨c,ε,hc,he,bound⟩ := h.quadraticBound big ne
  refine ⟨ε,he,?_⟩
  intro y u nz small
  by_cases e : chart x y = 0
  · have eq := sub_eq_zero.mp e
    rw [← line_smul y (ip x y)⁻¹ (inv_ne_zero nz), eq]
  obtain ⟨z,ht,hz⟩ := polar x (chart x y) (h.chartHoriz nz) e
  obtain ⟨i,hi⟩ := bound z _ ht small
  have eq : x + (Real.sqrt (mass (chart x y)) : ℂ) • z.val = (ip x y)⁻¹ • y := by
    rw [← hz, chart, add_sub_cancel]
  rw [h.chartZero u z.property.2 z.property.1 _ _ eq, abs_zero] at hi
  exact False.elim ((not_lt_of_ge (mul_nonneg hc.le (sq_nonneg _))) hi)

/-- Isolation in the ordinary vector topology modulo the free scalar phase. -/
theorem Fid.isolated (h : Fid x) (big : 1 < d) (ne : d ≠ 3) :
    {y | Fid y → line y = line x} ∈ 𝓝 x := by
  obtain ⟨ε,he,small⟩ := h.chartSmall big ne
  have c : Continuous (fun y => ip x y) := contIP continuous_const continuous_id
  have nz : ip x x ≠ 0 := h.unit.trans_ne one_ne_zero
  have cv : ContinuousAt (chart x) x :=
    ((c.continuousAt.inv₀ nz).smul continuousAt_id).sub continuousAt_const
  have f : ContinuousAt (fun y => Real.sqrt (mass (chart x y))) x :=
    Real.continuous_sqrt.continuousAt.comp (contMass.continuousAt.comp cv)
  have atX : Real.sqrt (mass (chart x x)) < ε := by
    rw [h.chartOrigin, (mass_eq_zero _).mpr rfl, Real.sqrt_zero]
    exact he
  have n : {y | ip x y ≠ 0} ∈ 𝓝 x := (isOpen_ne_fun c continuous_const).mem_nhds nz
  have m : {y | Real.sqrt (mass (chart x y)) < ε} ∈ 𝓝 x := f (Iio_mem_nhds atX)
  exact mem_of_superset (inter_mem n m) fun y hy u => small y u hy.1 hy.2

theorem finiteLarge (d : ℕ) [NeZero d] (big : 1 < d) (ne : d ≠ 3) :
    (fidLines d).Finite := by
  obtain ⟨s,hs⟩ := (compactFid d).elim_nhds_subcover'
    (fun x _ => {y | Fid y → line y = line x}) (fun x h => Fid.isolated h big ne)
  apply (s.finite_toSet.image (fun x => line x.val)).subset
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hs hy)
  exact ⟨x,hx,(h hy).symm⟩

theorem finiteOne : (fidLines 1).Finite := by
  apply (Set.finite_singleton (line (1 : Vec 1))).subset
  rintro _ ⟨x,h,rfl⟩
  have e : x = x 0 • (1 : Vec 1) := by
    funext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  have nz : x 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at e
    exact (Fid.nonzero h) e
  exact (congrArg line e).trans (line_smul _ _ nz)

/-- Finiteness of the normalized, physical cyclic Weyl-Heisenberg fiducial
lines in every positive dimension except three. -/
theorem finiteFiducialLines (d : ℕ) [NeZero d] (ne : d ≠ 3) : (fidLines d).Finite := by
  by_cases h : d = 1
  · subst d
    exact finiteOne
  · have pos := NeZero.pos d
    exact finiteLarge d (by omega) ne

end
end WH10

#print axioms WH10.polar
#print axioms WH10.Fid.chartSmall
#print axioms WH10.Fid.isolated
#print axioms WH10.finiteFiducialLines

end

-- Source WH10Orbit
section

/-! Identification with the real pairwise SIC equations. The line sets here
lie in one fixed copy of ℂ^d, before any geometric equivalence. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x : Vec d}

theorem χunit (k : ZMod d) : normSq (χ k) = 1 := by
  apply ofReal_injective
  rw [← mul_conj, χconj, ← χadd, add_neg_cancel, χzero, ofReal_one]

theorem orb_mul (x : Vec d) (w t : Label d) :
    orb (orb x w) t = χ (t.2*w.1) • orb x (t+w) := by
  funext i
  simp only [orb, Pi.smul_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, sub_sub,
    ← mul_assoc, ← χadd]
  rw [show t.2*(i-t.1) + w.2*(i-(t.1+w.1)) =
      t.2*w.1+(t.2+w.2)*(i-(t.1+w.1)) from by ring]

theorem orb_unit (n : ip x x = 1) (t : Label d) : ip (orb x t) (orb x t) = 1 := by
  rw [shift, sub_self, sub_self, A_zero, n, mul_zero, χzero, one_mul]

theorem pairSq (x : Vec d) (w t : Label d) :
    normSq (ip (orb x w) (orb x t)) = normSq (A x x (t-w)) := by
  rw [shift, normSq_mul, χunit, one_mul]

theorem off_iff (n : ip x x = 1) :
    Fid x ↔ ∀ t : Label d, t ≠ 0 → normSq (A x x t) = 1 / ((d:ℝ)+1) := by
  have eq (t : Label d) (ht : t ≠ 0) :
      ((d:ℂ)+1)*(A x x t * conj (A x x t)) = C d t ↔
      normSq (A x x t) = 1 / ((d:ℝ)+1) := by
    rw [eq_div_iff (by positivity : (d:ℝ)+1 ≠ 0)]
    simp only [C, delta, if_neg ht, add_zero, mul_conj]
    rw [mul_comm]
    norm_cast
  constructor
  · intro h t ht
    exact (eq t ht).mp (h.sic t)
  · intro h
    refine ⟨n, ?_⟩
    intro t
    by_cases ht : t = 0
    · simp [ht, A_zero, n, C, delta, add_comm]
    exact (eq t ht).mpr (h t ht)

/-- Every distinct pair of labels gives the prescribed squared angle.
The vectors are normalized with their ordinary Euclidean norm. -/
def PairwiseSIC (x : Vec d) : Prop :=
  (∀ t, mass (orb x t) = 1) ∧
  (∀ w t, w ≠ t → normSq (ip (orb x w) (orb x t)) = 1 / ((d:ℝ)+1))

theorem fid_iff_pairwise (x : Vec d) : Fid x ↔ PairwiseSIC x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro t
      apply ofReal_injective
      rw [mass_ip, orb_unit h.unit, ofReal_one]
    · intro w t ne
      rw [pairSq]
      exact (off_iff h.unit).mp h _ (sub_ne_zero.mpr ne.symm)
  · rintro ⟨u,h⟩
    have unit : ip x x = 1 := by
      have m := u 0
      rw [orb_zero] at m
      rw [← mass_ip, m, ofReal_one]
    apply (off_iff unit).mpr
    intro t ne
    simpa only [pairSq, sub_zero] using h 0 t ne.symm

theorem Fid.orbit (h : Fid x) (w : Label d) : Fid (orb x w) := by
  apply (off_iff (orb_unit h.unit w)).mpr
  intro t nz
  have e : ip (orb x w) (orb (orb x w) t) =
      χ (t.2*w.1) * ip (orb x w) (orb x (t+w)) := by
    rw [orb_mul]
    simpa only [map_one, one_smul, one_mul] using ip_scale (orb x w) (orb x (t+w)) 1
      (χ (t.2*w.1))
  rw [A, e, normSq_mul, χunit, one_mul, pairSq, add_sub_cancel_right]
  exact (off_iff h.unit).mp h _ nz

omit [NeZero d] in
theorem line_factor {x y : Vec d} (e : line x = line y) : ∃ c : ℂ, c • x = y := by
  apply Submodule.mem_span_singleton.mp
  change y ∈ line x
  rw [e]
  exact Submodule.subset_span (Set.mem_singleton y)

theorem Fid.distinct (h : Fid x) : Function.Injective (fun w => line (orb x w)) := by
  intro w t e
  by_contra ne
  obtain ⟨a,ha⟩ := line_factor e
  have n := orb_unit h.unit t
  rw [← ha, ip_scale, orb_unit h.unit, mul_one, ← normSq_eq_conj_mul_self] at n
  have na := ofReal_eq_one.mp n
  have ang := ((fid_iff_pairwise x).mp h).2 w t ne
  have eq : ip (orb x w) (orb x t) = a := by
    rw [← ha]
    simpa only [map_one, one_mul, one_smul, orb_unit h.unit, mul_one] using
      ip_scale (orb x w) (orb x w) 1 a
  rw [eq, na, eq_div_iff (by positivity : (d:ℝ)+1 ≠ 0), one_mul] at ang
  exact dr d (add_eq_right.mp ang)

def lines (x : Vec d) := Set.range (fun w => line (orb x w))
def cyclicSICs (d : ℕ) [NeZero d] := lines '' {x : Vec d | PairwiseSIC x}

theorem Fid.orbitCard (h : Fid x) : (lines x).ncard = d^2 := by
  rw [lines, Set.ncard_range_of_injective h.distinct, Nat.card_eq_fintype_card]
  simp [Label, ZMod.card, sq]

theorem cyclicSICs_subset (d : ℕ) [NeZero d] : cyclicSICs d ⊆ 𝒫 (fidLines d) := by
  rintro _ ⟨x,h,rfl⟩
  apply Set.mem_powerset
  rintro _ ⟨w,rfl⟩
  exact ⟨orb x w, ((fid_iff_pairwise x).mpr h).orbit w,rfl⟩

theorem union_cyclicSICs (d : ℕ) [NeZero d] : ⋃₀ cyclicSICs d = fidLines d := by
  apply Set.Subset.antisymm (Set.subset_powerset_iff.mp (cyclicSICs_subset d))
  rintro _ ⟨x,h,rfl⟩
  exact Set.mem_sUnion.mpr ⟨lines x,⟨x,(fid_iff_pairwise x).mp h,rfl⟩,0,congrArg line (orb_zero x)⟩

theorem finiteCyclicSICs (d : ℕ) [NeZero d] (ne : d ≠ 3) : (cyclicSICs d).Finite :=
  (finiteFiducialLines d ne).powerset.subset (cyclicSICs_subset d)

theorem finiteEquiv (d : ℕ) [NeZero d] :
    (cyclicSICs d).Finite ↔ (fidLines d).Finite := by
  refine ⟨?_, fun h => h.powerset.subset (cyclicSICs_subset d)⟩
  intro h
  rw [← union_cyclicSICs]
  apply h.sUnion
  rintro _ ⟨x,_,rfl⟩
  exact Set.finite_range _

end
end WH10

#print axioms WH10.fid_iff_pairwise
#print axioms WH10.Fid.distinct
#print axioms WH10.Fid.orbitCard
#print axioms WH10.finiteCyclicSICs
#print axioms WH10.finiteEquiv

end

-- Source WH10Three
section

/-! Dimension three really is exceptional. We parametrize a circle minus
one point by a rational function of a real variable. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

def phase (r : ℝ) : ℂ := (r + I) / (r - I)

theorem denNe (r : ℝ) : (r:ℂ)-I ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  simp at e

theorem phaseUnit (r : ℝ) : normSq (phase r) = 1 := by
  have e : (r:ℂ)+I = conj ((r:ℂ)-I) := by simp
  rw [phase, normSq_div, e, normSq_conj, div_self (normSq_pos.mpr (denNe r)).ne']

theorem phaseInj : Function.Injective phase := by
  intro p q eq
  have e := (div_eq_div_iff (denNe p) (denNe q)).mp eq
  have h := congrArg Complex.im e
  simp only [mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im] at h
  linarith

def v3 (r : ℝ) (i : ZMod 3) : ℂ := if i=0 then 0 else if i=1 then τ else τ*phase r

theorem v30 (r : ℝ) : v3 r 0 = 0 := if_pos rfl
theorem v31 (r : ℝ) : v3 r 1 = τ := by simp [v3]
theorem v32 (r : ℝ) : v3 r 2 = τ * phase r := by
  rw [v3, if_neg (by decide), if_neg (by decide)]

theorem normτ : normSq τ = 1/2 := by
  apply ofReal_injective
  rw [normSq_eq_conj_mul_self, τsq]
  norm_num

theorem v3Inj : Function.Injective (fun r => line (v3 r)) := by
  intro r s e
  obtain ⟨a,ha⟩ := line_factor e
  have nz : τ ≠ 0 := normSq_pos.mp (by rw [normτ]; norm_num)
  have f := congrFun ha 1
  rw [Pi.smul_apply, smul_eq_mul, v31, v31] at f
  have a1 := mul_right_cancel₀ nz (f.trans (one_mul τ).symm)
  rw [a1, one_smul] at ha
  have h := congrFun ha 2
  rw [v32, v32] at h
  exact phaseInj (mul_left_cancel₀ nz h)

theorem sum3 (f : ZMod 3 → ℂ) : (∑ i, f i) = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0,1,2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

theorem norm3 (r : ℝ) : ip (v3 r) (v3 r) = 1 := by
  rw [ip, sum3, v30, v31, v32, map_zero, zero_mul, zero_add, τsq,
    ← normSq_eq_conj_mul_self, normSq_mul, normτ, phaseUnit]
  norm_num

theorem clock3 (r : ℝ) (b : ZMod 3) (nz : b ≠ 0) :
    A (v3 r) (v3 r) (0,b) = -(1/2) := by
  have e := χorth b
  rw [sum3, zero_mul, χzero, one_mul, mul_comm 2 b, if_neg nz] at e
  have q : conj (τ*phase r) * (τ*phase r) = 1/2 := by
    rw [← normSq_eq_conj_mul_self, normSq_mul, normτ, phaseUnit]
    norm_num
  rw [A, ip, sum3]
  simp only [orb, sub_zero, v30, v31, v32, map_zero, zero_mul, zero_add, mul_one]
  rw [mul_left_comm _ (χ b), τsq, mul_left_comm _ (χ (b*2)), q]
  linear_combination e / 2

theorem fid3 (r : ℝ) : Fid (v3 r) := by
  apply (off_iff (norm3 r)).mpr
  rintro ⟨a,b⟩ nz
  rcases (by decide : ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i=2) a with h|h|h
  · subst a
    have ne : b ≠ 0 := by rintro rfl; exact nz rfl
    rw [clock3 r b ne, normSq_neg, normSq_div, normSq_one]
    norm_num [normSq_ofNat]
  · subst a
    rw [A, ip, sum3]
    simp only [orb, v30, v31, v32, map_zero, zero_mul, zero_add, sub_self,
      mul_zero, show (2:ZMod 3)-1=1 by decide, normSq_mul, normSq_conj, normτ, phaseUnit, χunit]
    norm_num
  · subst a
    rw [A, ip, sum3]
    simp only [orb, v30, v31, v32, map_zero, zero_mul, zero_add, sub_self,
      mul_zero, add_zero, show (1:ZMod 3)-2=2 by decide,
      normSq_mul, normSq_conj, normτ, phaseUnit, χunit]
    norm_num

theorem infiniteThree : (fidLines 3).Infinite := by
  apply (Set.infinite_range_of_injective v3Inj).mono
  rintro _ ⟨r,rfl⟩
  exact ⟨v3 r,fid3 r,rfl⟩

theorem lines_iff (d : ℕ) [NeZero d] : (fidLines d).Finite ↔ d ≠ 3 := by
  refine ⟨?_, finiteFiducialLines d⟩
  rintro h rfl
  exact infiniteThree h

/-- Boundedness for the fixed cyclic action, including the exception. -/
theorem cyclic_boundedness (d : ℕ) [NeZero d] : (cyclicSICs d).Finite ↔ d ≠ 3 :=
  (finiteEquiv d).trans (lines_iff d)

end
end WH10

#print axioms WH10.v3Inj
#print axioms WH10.fid3
#print axioms WH10.infiniteThree
#print axioms WH10.lines_iff
#print axioms WH10.cyclic_boundedness

end

-- Source WH10Word
section

/-! Connect the label description to words in the actual shift, clock and
central scalar, with inverses. All equalities between lines are equalities
between complex subspaces, so the central generator has trivial action. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate Real
noncomputable section

variable {d : ℕ} [NeZero d] {x y : Vec d}

def central (d : ℕ) := -exp (↑(π/d : ℝ) * I)
def shiftVec (x : Vec d) (i : ZMod d) := x (i-1)
def unshiftVec (x : Vec d) (i : ZMod d) := x (i+1)
def clockVec (x : Vec d) (i : ZMod d) := root d ^ i.val * x i
def unclockVec (x : Vec d) (i : ZMod d) := (root d ^ i.val)⁻¹ * x i

omit [NeZero d] in
theorem shiftWord (x : Vec d) : shiftVec x = orb x (1,0) := by
  funext i
  simp [orb, shiftVec, χzero]

omit [NeZero d] in
theorem unshiftWord (x : Vec d) : unshiftVec x = orb x (-1,0) := by
  funext i
  simp [orb, unshiftVec, χzero]

omit [NeZero d] in
theorem clockWord (x : Vec d) : clockVec x = orb x (0,1) := by
  funext i
  simp [orb, clockVec, χ]

theorem unclockWord (x : Vec d) : unclockVec x = orb x (0,-1) := by
  funext i
  have inv : (χ i)⁻¹ = χ (-i) := by
    apply mul_left_cancel₀ (χne i)
    rw [mul_inv_cancel₀ (χne i), ← χadd, add_neg_cancel, χzero]
  simp only [orb, unclockVec, sub_zero, neg_one_mul]
  exact congrArg (· * x i) inv

/-- Finite words in the fixed linear generators and their inverses. -/
inductive Word (x : Vec d) : Vec d → Prop where
  | start : Word x x
  | shift {y} : Word x y → Word x (shiftVec y)
  | unshift {y} : Word x y → Word x (unshiftVec y)
  | clock {y} : Word x y → Word x (clockVec y)
  | unclock {y} : Word x y → Word x (unclockVec y)
  | scalar {y} : Word x y → Word x (central d • y)
  | unscalar {y} : Word x y → Word x ((central d)⁻¹ • y)

omit [NeZero d] in
theorem orb_smul (x : Vec d) (a : ℂ) (w : Label d) :
    orb (a • x) w = a • orb x w := by
  funext i
  exact mul_left_comm _ a _

omit [NeZero d] in
theorem centralNe (d : ℕ) : central d ≠ 0 := neg_ne_zero.mpr (exp_ne_zero _)

theorem orb_step (w : Label d) (h : line y ∈ lines x) : line (orb y w) ∈ lines x := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨a,ha⟩ := line_factor hv
  by_cases nz : a = 0
  · rw [nz, zero_smul] at ha
    rw [← ha] at hv ⊢
    have e : orb (0 : Vec d) w = 0 := by
      funext i
      exact mul_zero _
    exact ⟨v, by rw [e]; exact hv⟩
  refine ⟨w+v,?_⟩
  rw [← ha, orb_smul, line_smul _ _ nz, orb_mul, line_smul _ _ (χne _)]

theorem Word.mem (h : Word x y) : line y ∈ lines x := by
  induction h with
  | start => exact ⟨0,congrArg line (orb_zero x)⟩
  | shift _ ih => rw [shiftWord]; exact orb_step _ ih
  | unshift _ ih => rw [unshiftWord]; exact orb_step _ ih
  | clock _ ih => rw [clockWord]; exact orb_step _ ih
  | unclock _ ih => rw [unclockWord]; exact orb_step _ ih
  | scalar _ ih => rw [line_smul _ _ (centralNe d)]; exact ih
  | unscalar _ ih => rw [line_smul _ _ (inv_ne_zero (centralNe d))]; exact ih

theorem Word.clockPow (x : Vec d) (n : ℕ) : Word x (orb x (0,(n:ZMod d))) := by
  induction n with
  | zero => simpa [show ((0,0) : Label d) = 0 from rfl, orb_zero] using Word.start (x:=x)
  | succ n ih =>
    have e := Word.clock ih
    rw [clockWord, orb_mul, mul_zero, χzero, one_smul,
      show ((0,1) : Label d) + (0,(n:ZMod d)) = (0,((n+1:ℕ) : ZMod d)) from by
        simp [add_comm]] at e
    exact e

theorem Word.shiftPow (x : Vec d) (n : ℕ) (b : ZMod d) :
    Word x (orb x ((n:ZMod d),b)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, ZMod.natCast_zmod_val] using Word.clockPow x b.val
  | succ n ih =>
    have e := Word.shift ih
    rw [shiftWord, orb_mul, zero_mul, χzero, one_smul,
      show ((1,0) : Label d) + ((n:ZMod d),b) = (((n+1:ℕ) : ZMod d),b) from by
        simp [add_comm]] at e
    exact e

theorem Word.label (x : Vec d) (w : Label d) : Word x (orb x w) := by
  simpa only [ZMod.natCast_zmod_val] using Word.shiftPow x w.1.val w.2

/-- Reachability by the generated group coincides with the displacement orbit. -/
theorem word_iff_mem (x : Vec d) (L : Submodule ℂ (Vec d)) :
    (∃ y, Word x y ∧ line y = L) ↔ L ∈ lines x := by
  constructor
  · rintro ⟨y,h,rfl⟩
    exact h.mem
  · rintro ⟨w,rfl⟩
    exact ⟨orb x w,Word.label x w,rfl⟩

end
end WH10

#print axioms WH10.Word.mem
#print axioms WH10.Word.label
#print axioms WH10.word_iff_mem

end

-- Source WH10Geometry
section

/-! A geometric statement whose input has no ordering of the lines by labels.
The transitivity clause uses words in the three standard generators. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x y : Vec d}

/-- A SIC of d² complex lines on which the specified cyclic WH group acts
transitively. The angle condition quantifies over all unit representatives. -/
structure Geometric (S : Set (Submodule ℂ (Vec d))) : Prop where
  size : S.ncard = d^2
  reps : ∀ L ∈ S, ∃ x, ip x x = 1 ∧ line x = L
  angle : ∀ x y, ip x x = 1 → ip y y = 1 → line x ∈ S → line y ∈ S →
    line x ≠ line y → normSq (ip x y) = 1 / ((d:ℝ)+1)
  transitive : ∀ x, ip x x = 1 → line x ∈ S →
    ∀ L ∈ S, ∃ y, Word x y ∧ line y = L

theorem unitFactor (ux : ip x x = 1) (uy : ip y y = 1)
    (e : line x = line y) : ∃ a : ℂ, a • x = y ∧ normSq a = 1 := by
  obtain ⟨a,ha⟩ := line_factor e
  rw [← ha, ip_scale, ux, mul_one, ← normSq_eq_conj_mul_self] at uy
  exact ⟨a,ha,ofReal_eq_one.mp uy⟩

theorem Fid.geometric (h : Fid x) : Geometric (lines x) := by
  refine ⟨h.orbitCard, ?_, ?_, ?_⟩
  · rintro _ ⟨w,rfl⟩
    exact ⟨orb x w,orb_unit h.unit w,rfl⟩
  · rintro p q up uq ⟨v,hv⟩ ⟨w,hw⟩ ne
    obtain ⟨a,ha,na⟩ := unitFactor (orb_unit h.unit v) up hv
    obtain ⟨b,hb,nb⟩ := unitFactor (orb_unit h.unit w) uq hw
    have vw : v ≠ w := fun e => ne (hv.symm.trans (e ▸ hw))
    rw [← ha, ← hb, ip_scale, normSq_mul, normSq_mul, normSq_conj, na, nb, one_mul, one_mul]
    exact ((fid_iff_pairwise x).mp h).2 v w vw
  · rintro p up ⟨v,hv⟩ _ ⟨w,rfl⟩
    apply (word_iff_mem _ _).mpr
    obtain ⟨a,ha,na⟩ := unitFactor (orb_unit h.unit v) up hv
    have ne := normSq_pos.mp (na.symm ▸ (by norm_num : (0:ℝ)<1))
    refine ⟨w-v,?_⟩
    change line (orb p (w-v)) = line (orb x w)
    rw [← ha, orb_smul, line_smul _ _ ne, orb_mul, line_smul _ _ (χne _),
      sub_add_cancel]

theorem cardLabels (d : ℕ) [NeZero d] : (Set.univ : Set (Label d)).ncard = d^2 := by
  simp [Set.ncard_univ, Nat.card_eq_fintype_card, Label, ZMod.card, sq]

theorem Geometric.cover {S : Set (Submodule ℂ (Vec d))} (h : Geometric S)
    (ux : ip x x = 1) (hx : line x ∈ S) : S = lines x := by
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.finite_range _)
  · intro L hL
    exact (word_iff_mem x L).mp (h.transitive x ux hx L hL)
  · rw [h.size, ← Set.image_univ, ← cardLabels d]
    exact Set.ncard_image_le

theorem Geometric.fid {S : Set (Submodule ℂ (Vec d))} (h : Geometric S)
    (ux : ip x x = 1) (hx : line x ∈ S) : Fid x := by
  have eq := h.cover ux hx
  have sz : (lines x).ncard = (Set.univ : Set (Label d)).ncard := by
    rw [← eq, h.size, cardLabels]
  rw [lines, ← Set.image_univ] at sz
  have inj := Set.injOn_of_ncard_image_eq sz
  apply (off_iff ux).mpr
  intro t nz
  have mem : line (orb x t) ∈ S := by rw [eq]; exact ⟨t,rfl⟩
  have neq : line x ≠ line (orb x t) := by
    intro e
    have u : line (orb x t) = line (orb x 0) := by rw [orb_zero,e]
    exact nz (inj (Set.mem_univ _) (Set.mem_univ _) u)
  exact h.angle x (orb x t) ux (orb_unit ux t) hx mem neq

theorem geometric_eq (d : ℕ) [NeZero d] :
    {S : Set (Submodule ℂ (Vec d)) | Geometric S} = cyclicSICs d := by
  ext S
  constructor
  · intro h
    change Geometric S at h
    obtain ⟨L,hl⟩ := Set.nonempty_of_ncard_ne_zero
      (h.size.trans_ne (pow_ne_zero _ (NeZero.ne d)))
    obtain ⟨x,ux,rfl⟩ := h.reps L hl
    exact ⟨x,(fid_iff_pairwise x).mp (h.fid ux hl),(h.cover ux hl).symm⟩
  · rintro ⟨x,h,rfl⟩
    exact ((fid_iff_pairwise x).mpr h).geometric

/-- Finiteness of the unordered transitive sets of d² standard complex SIC
lines, for the fixed cyclic WH group generated by X, Z and -exp(πi/d)I. -/
theorem geometric_boundedness (d : ℕ) [NeZero d] :
    {S : Set (Submodule ℂ (Vec d)) | Geometric S}.Finite ↔ d ≠ 3 := by
  rw [geometric_eq, cyclic_boundedness]

end
end WH10

#print axioms WH10.Fid.geometric
#print axioms WH10.Geometric.fid
#print axioms WH10.geometric_eq
#print axioms WH10.geometric_boundedness

end

-- Source Review10Statement
section

/-! A coordinate restatement, using the order Z^b X^a and the Euclidean
sum, written separately from the forward formalization. No WH10 notions
occur in the definitions of translated, angleTest or orbitSets. -/
namespace Review10
open Complex Finset
open scoped ComplexConjugate Real
noncomputable section

variable {d : ℕ} [NeZero d]

def translated (x : ZMod d → ℂ) (t : ZMod d × ZMod d) (k : ZMod d) : ℂ :=
  exp (↑(2 * π / d : ℝ) * I) ^ (t.2.val * k.val) * x (k - t.1)

def angleTest (x : ZMod d → ℂ) : Prop :=
  (∑ k, normSq (x k)) = 1 ∧
  ∀ a b : ZMod d, (a,b) ≠ (0,0) →
    normSq (∑ k, conj (x k) * translated x (a,b) k) = 1 / ((d : ℝ) + 1)

def orbitSets (d : ℕ) [NeZero d] : Set (Set (Submodule ℂ (ZMod d → ℂ))) :=
  {S | ∃ x : ZMod d → ℂ, angleTest x ∧
    S = Set.range (fun t => Submodule.span ℂ ({translated x t} : Set (ZMod d → ℂ)))}

open WH10 Audit09

theorem scalar (x : ZMod d → ℂ) (t : ZMod d × ZMod d) :
    translated x t = χ (t.2*t.1) • orb x t := by
  funext k
  change root d ^ (t.2.val * k.val) * x (k-t.1) =
    χ (t.2*t.1) * (χ (t.2*(k-t.1)) * x (k-t.1))
  rw [← mul_assoc, ← χadd, mul_sub, add_sub_cancel, χ, ZMod.val_mul, mod_pow]

theorem angle_iff (x : ZMod d → ℂ) : angleTest x ↔ Fid x := by
  have e (a b : ZMod d) :
      normSq (∑ k, conj (x k) * translated x (a,b) k) =
        normSq (A x x (a,b)) := by
    change normSq (ip x (translated x (a,b))) = _
    rw [scalar]
    have l := ip_scale x (orb x (a,b)) 1 (χ (b*a))
    simp only [one_smul, map_one, one_mul] at l
    rw [l, normSq_mul, χunit, one_mul]
    rfl
  constructor
  · rintro ⟨u,h⟩
    have unit : ip x x = 1 := by rw [← mass_ip, mass, u, ofReal_one]
    apply (off_iff unit).mpr
    rintro ⟨a,b⟩ neq
    rw [← e a b]
    exact h a b neq
  · intro h
    refine ⟨?_, ?_⟩
    · change mass x = 1
      apply ofReal_injective
      rw [mass_ip, h.unit, ofReal_one]
    · intro a b neq
      rw [e]
      exact (off_iff h.unit).mp h _ neq

theorem sets_eq (d : ℕ) [NeZero d] : orbitSets d = cyclicSICs d := by
  have eq (x : ZMod d → ℂ) :
      Set.range (fun t => Submodule.span ℂ ({translated x t} : Set (ZMod d → ℂ))) =
      lines x := by
    apply congrArg Set.range
    funext t
    change line (translated x t) = _
    rw [scalar, line_smul _ _ (χne _)]
  ext S
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x, (fid_iff_pairwise x).mp ((angle_iff x).mp h), (eq x).symm⟩
  · rintro ⟨x,h,rfl⟩
    exact ⟨x, (angle_iff x).mpr ((fid_iff_pairwise x).mpr h), (eq x).symm⟩

theorem boundedness (d : ℕ) [NeZero d] : (orbitSets d).Finite ↔ d ≠ 3 := by
  rw [sets_eq, cyclic_boundedness]

end
end Review10

#print axioms Review10.scalar
#print axioms Review10.angle_iff
#print axioms Review10.sets_eq
#print axioms Review10.boundedness

end

-- Source WH10Relative
section

/-! Quadratic bound for the relative residual as written in the paper.
The output function uses the maximum norm, so its bound also controls
the Euclidean norm from below. -/

namespace WH10
open Finset Complex Audit09 Filter Asymptotics
open scoped ComplexConjugate Topology
noncomputable section

variable {d : ℕ} [NeZero d] {x : Vec d}

def renormalize (x y : Vec d) : Vec d := ((Real.sqrt (1 + mass y) : ℂ)⁻¹) • (x+y)

def Phi (x y : Vec d) (i : Label d) : ℝ :=
  normSq (A (renormalize x y) (renormalize x y) i) / normSq (A x x i) - 1

theorem Phi_formula (x y : Vec d) (i : Label d) : Phi x y i =
    normSq (A (x+y) (x+y) i) / ((1+mass y)^2 * normSq (A x x i)) - 1 := by
  have p := mass_nn y
  have eq : conj ((Real.sqrt (1+mass y) : ℂ)⁻¹) * (Real.sqrt (1+mass y) : ℂ)⁻¹ =
      ((1+mass y : ℝ) : ℂ)⁻¹ := by
    rw [map_inv₀, conj_ofReal, ← sq, inv_pow, ← ofReal_pow, Real.sq_sqrt (by positivity)]
  rw [Phi, renormalize, A_scale, eq, normSq_mul, normSq_inv, normSq_ofReal, ← sq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem Fid.overlapBounds (h : Fid x) (i : Label d) :
    0 < normSq (A x x i) ∧ normSq (A x x i) ≤ 1 := by
  by_cases hi : i = 0
  · simp [hi, A_zero, h.unit]
  rw [(off_iff h.unit).mp h _ hi]
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
    (by simp)⟩

theorem Fid.relativeBound (h : Fid x) (big : 1 < d) (ne : d ≠ 3) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ y, ip x y = 0 → Real.sqrt (mass y) < ε →
      c * mass y ≤ ‖Phi x y‖ := by
  obtain ⟨c,ε,hc,he,bound⟩ := h.quadraticBound big ne
  refine ⟨c/4,min ε 1,by positivity,by positivity,?_⟩
  intro y o small
  by_cases nz : y = 0
  · rw [(mass_eq_zero y).mpr nz, mul_zero]
    exact norm_nonneg _
  obtain ⟨z,ht,hz⟩ := polar x y o nz
  have em := mass_nn y
  have te := Real.sq_sqrt em
  obtain ⟨a,b⟩ := lt_min_iff.mp small
  obtain ⟨i,hi⟩ := bound z _ ht a
  obtain ⟨lo,up⟩ := h.overlapBounds i
  have my : mass y ≤ 1 := (Real.sqrt_le_iff.mp b.le).2.trans_eq (one_pow _)
  let den := (1+mass y)^2 * normSq (A x x i)
  have pd : 0 < den := by unfold den; positivity
  have ud : den ≤ 4 := by
    apply le_trans (mul_le_of_le_one_right (sq_nonneg _) up)
    nlinarith
  have e : err x z.val (Real.sqrt (mass y)) i = Phi x y i * den := by
    rw [err, ← hz, te, Phi_formula]
    change _ - den = (_ / den - 1) * den
    rw [sub_mul, div_mul_cancel₀ _ pd.ne', one_mul]
  rw [te, e, abs_mul, abs_of_pos pd] at hi
  have est := hi.trans_le (mul_le_mul_of_nonneg_left ud (abs_nonneg _))
  have pi : |Phi x y i| ≤ ‖Phi x y‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ _
  linarith

theorem mass_real_mul (a : ℝ) (v : Vec d) :
    mass ((a:ℂ) • v) = a^2 * mass v := by
  apply ofReal_injective
  rw [mass_ip, ofReal_mul, mass_ip, ip_scale, conj_ofReal, ofReal_pow, sq]

/-- The order-two error bound rules out even a little-o second-order
deformation with nonzero velocity. -/
theorem Fid.rigidity (h : Fid x) (big : 1 < d) (ne : d ≠ 3)
    (z b : Vec d) (oz : ip x z = 0) (ob : ip x b = 0)
    (small : (fun t : ℝ => Phi x ((t:ℂ) • z + (t:ℂ)^2 • b)) =o[𝓝 0] fun t => t^2) :
    z = 0 := by
  by_contra nz
  obtain ⟨c,ε,hc,he,bound⟩ := h.relativeBound big ne
  have mz : 0 < mass z := lt_of_le_of_ne (mass_nn z) (Ne.symm (mt (mass_eq_zero z).mp nz))
  let p := fun t : ℝ => (t:ℂ) • z + (t:ℂ)^2 • b
  let q := fun t : ℝ => z + (t:ℂ) • b
  have cp : Continuous p := (continuous_ofReal.smul continuous_const).add
    ((continuous_ofReal.pow 2).smul continuous_const)
  have cq : Continuous q := continuous_const.add (continuous_ofReal.smul continuous_const)
  have p0 : p 0 = 0 := by simp [p]
  have q0 : q 0 = z := by simp [q]
  have radius : ∀ᶠ t in 𝓝 (0:ℝ), Real.sqrt (mass (p t)) < ε := by
    have e : Real.sqrt (mass (p 0)) < ε := by
      rw [p0, (mass_eq_zero _).mpr rfl, Real.sqrt_zero]
      exact he
    exact ((Real.continuous_sqrt.comp (contMass.comp cp)).tendsto 0).eventually (gt_mem_nhds e)
  have minmass : ∀ᶠ t in 𝓝 (0:ℝ), mass z / 2 < mass (q t) := by
    have e : mass z / 2 < mass (q 0) := by rw [q0]; linarith
    exact ((contMass.comp cq).tendsto 0).eventually (lt_mem_nhds e)
  have upper := small.def (by positivity : 0 < c * (mass z / 2))
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp ((radius.and minmass).and upper)
  let t := δ / 2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨⟨lim,low⟩,high⟩ := hδ (y:=t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    unfold t
    linarith)
  have o : ip x (p t) = 0 := by
    simpa only [A_zero, oz, ob, mul_zero, add_zero] using A_right x z b t ((t:ℂ)^2) 0
  have m : mass (p t) = t^2 * mass (q t) := by
    rw [← mass_real_mul]
    simp only [p, q, smul_add, smul_smul, sq]
  have eq := bound _ o lim
  rw [m] at eq
  change ‖Phi x (p t)‖ ≤ c * (mass z / 2) * ‖t^2‖ at high
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at high
  have strict := mul_lt_mul_of_pos_left low (show 0 < c * t^2 by positivity)
  linarith

theorem Fid.rigidityBigO (h : Fid x) (big : 1 < d) (ne : d ≠ 3)
    (z b : Vec d) (oz : ip x z = 0) (ob : ip x b = 0)
    (small : (fun t : ℝ => Phi x ((t:ℂ) • z + (t:ℂ)^2 • b)) =O[𝓝 0] fun t => t^3) :
    z = 0 := h.rigidity big ne z b oz ob
      (small.trans_isLittleO (isLittleO_pow_pow (by decide : 2 < 3)))

end
end WH10

#print axioms WH10.Phi_formula
#print axioms WH10.Fid.relativeBound
#print axioms WH10.Fid.rigidity
#print axioms WH10.Fid.rigidityBigO

end

-- Source WH10Dual
section

/-! A first-order dual number algebra and partial derivation graphs.
This algebraic appendix uses only univariate polynomial machinery. -/

namespace WH10.Alg
open Polynomial
noncomputable section

/-- Integer-polynomial formulation of algebraicity over the rationals. -/
def Algebraic (x : ℂ) : Prop :=
  ∃ p : ℤ[X], p ≠ 0 ∧ p.eval₂ (Int.castRingHom ℂ) x = 0

@[ext] structure Jet where
  v : ℂ
  w : ℂ

namespace Jet

instance : Zero Jet := ⟨⟨0,0⟩⟩
instance : One Jet := ⟨⟨1,0⟩⟩
instance : Add Jet := ⟨fun x y => ⟨x.v+y.v,x.w+y.w⟩⟩
instance : Neg Jet := ⟨fun x => ⟨-x.v,-x.w⟩⟩
instance : Mul Jet := ⟨fun x y => ⟨x.v*y.v,x.v*y.w+x.w*y.v⟩⟩

@[simp] theorem zero_v : (0 : Jet).v = 0 := rfl
@[simp] theorem zero_w : (0 : Jet).w = 0 := rfl
@[simp] theorem one_v : (1 : Jet).v = 1 := rfl
@[simp] theorem one_w : (1 : Jet).w = 0 := rfl
@[simp] theorem add_v (x y : Jet) : (x+y).v = x.v+y.v := rfl
@[simp] theorem add_w (x y : Jet) : (x+y).w = x.w+y.w := rfl
@[simp] theorem neg_v (x : Jet) : (-x).v = -x.v := rfl
@[simp] theorem neg_w (x : Jet) : (-x).w = -x.w := rfl
@[simp] theorem mul_v (x y : Jet) : (x*y).v = x.v*y.v := rfl
@[simp] theorem mul_w (x y : Jet) : (x*y).w = x.v*y.w+x.w*y.v := rfl

instance : CommRing Jet where
  add_assoc a b c := by ext <;> simp [add_assoc]
  add_comm a b := by ext <;> simp [add_comm]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_comm a b := by ext <;> simp only [mul_v,mul_w] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_v,mul_w] <;> ring
  mul_one a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  zero_mul a := by ext <;> simp
  left_distrib a b c := by ext <;> simp only [mul_v,mul_w,add_v,add_w] <;> ring
  right_distrib a b c := by ext <;> simp only [mul_v,mul_w,add_v,add_w] <;> ring

def fst : Jet →+* ℂ where
  toFun := v
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem eval_v {R : Type*} [CommRing R] (f : R →+* Jet)
    (t : Jet) (p : R[X]) :
    (p.eval₂ f t).v = p.eval₂ (fst.comp f) t.v := by
  induction p using Polynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; rfl
  | add p q hp hq => rw [eval₂_add, eval₂_add, add_v, hp, hq]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, eval₂_mul_X, eval₂_mul_X, mul_v, h]

theorem eval_w {R : Type*} [CommRing R] (f : R →+* Jet)
    (x u : ℂ) (p : R[X]) :
    (p.eval₂ f ⟨x,u⟩).w = (p.eval₂ f ⟨x,0⟩).w +
      u * (derivative p).eval₂ (fst.comp f) x := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, map_add, eval₂_add, add_w, add_w, hp, hq]
    ring
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, eval₂_add, eval₂_mul_X,
      mul_one, eval₂_mul_X, eval₂_mul_X, mul_w, mul_w, h, eval_v, eval_v]
    dsimp only
    ring

end Jet

def Coherent (S : Subring Jet) : Prop := ∀ j ∈ S, j.v = 0 → j = 0

def first (S : Subring Jet) : S →+* ℂ := Jet.fst.comp S.subtype

theorem Coherent.inj {S : Subring Jet} (h : Coherent S) : Function.Injective (first S) := by
  intro a b e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (S.sub_mem a.property b.property)
  change first S (a-b) = 0
  rw [map_sub, sub_eq_zero.mpr e]

theorem Coherent.eq {S : Subring Jet} (h : Coherent S) {a b : Jet}
    (ha : a ∈ S) (hb : b ∈ S) (e : a.v = b.v) : a = b :=
  congrArg Subtype.val (h.inj (a₁:=⟨a,ha⟩) (a₂:=⟨b,hb⟩) e)

theorem initial {x : ℂ} (ht : ¬ Algebraic x) :
    ∃ S : Subring Jet, Coherent S ∧ (⟨x,1⟩ : Jet) ∈ S := by
  let f := Int.castRingHom Jet
  let φ := eval₂RingHom f (⟨x,1⟩ : Jet)
  refine ⟨φ.range, ?_, X, eval₂_X _ _⟩
  rintro _ ⟨p,rfl⟩ e
  change (p.eval₂ f ⟨x,1⟩).v = 0 at e
  rw [Jet.eval_v] at e
  have eq : Jet.fst.comp f = Int.castRingHom ℂ := by ext a; simp [f]
  rw [eq] at e
  have z : p = 0 := by
    by_contra nz
    exact ht ⟨p,nz,e⟩
  rw [z,map_zero]

end
end WH10.Alg

#print axioms WH10.Alg.Jet.eval_w
#print axioms WH10.Alg.initial

end

-- Source WH10Extend
section

/-! Extend partial complex derivations by a single element. The base is only
a subring. Cross-multiplying leading coefficients avoids any division there. -/

namespace WH10.Alg
open Polynomial
noncomputable section

theorem least {α : Type*} (P : α → Prop) (m : α → ℕ) (h : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → m a ≤ m b := by
  classical
  have e : ∃ n, ∃ a, P a ∧ m a = n := by
    obtain ⟨a,ha⟩ := h
    exact ⟨m a,a,ha,rfl⟩
  obtain ⟨a,ha,q⟩ := Nat.find_spec e
  exact ⟨a,ha,fun b hb => q.trans_le (Nat.find_min' e ⟨b,hb,rfl⟩)⟩

def reduce {R : Type*} [CommRing R] (p q : R[X]) :=
  C p.leadingCoeff * q - (C q.leadingCoeff * p) * X^(q.natDegree-p.natDegree)

theorem reduce_lt {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (le : p.natDegree ≤ q.natDegree) (nz : reduce p q ≠ 0) :
    (reduce p q).natDegree < q.natDegree := by
  have pn : p.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hp
  have qn : q.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hq
  have a : C p.leadingCoeff * q ≠ 0 := mul_ne_zero (C_ne_zero.mpr pn) hq
  have b : C q.leadingCoeff * p ≠ 0 := mul_ne_zero (C_ne_zero.mpr qn) hp
  have ex : (X : R[X])^(q.natDegree-p.natDegree) ≠ 0 := pow_ne_zero _ X_ne_zero
  have e : (C p.leadingCoeff * q).degree =
      ((C q.leadingCoeff * p) * X^(q.natDegree-p.natDegree)).degree := by
    rw [degree_eq_natDegree a, degree_eq_natDegree (mul_ne_zero b ex), natDegree_mul b ex,
      natDegree_C_mul pn, natDegree_C_mul qn, natDegree_X_pow, Nat.add_sub_of_le le]
  have h := degree_sub_lt e a (by
    simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
    rw [mul_comm])
  rw [degree_eq_natDegree a, natDegree_C_mul pn] at h
  exact (natDegree_lt_iff_degree_lt nz).mpr h

variable {S : Subring Jet}

theorem first_ne (h : Coherent S) {a : S} (ha : a ≠ 0) : first S a ≠ 0 := by
  intro e
  apply ha
  apply h.inj
  exact e.trans (map_zero _).symm

theorem Jet.cancel {a b : Jet} (ha : a.v ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro e
  apply hb
  have ev := congrArg Jet.v e
  have ew := congrArg Jet.w e
  rw [mul_v, zero_v] at ev
  have bv := (mul_eq_zero.mp ev).resolve_left ha
  rw [mul_w,bv,mul_zero,add_zero,zero_w] at ew
  exact Jet.ext bv ((mul_eq_zero.mp ew).resolve_left ha)

theorem extendEval (h : Coherent S) (x : ℂ) :
    ∃ j : Jet, j.v = x ∧ ∀ p : S[X], p.eval₂ (first S) x = 0 →
      p.eval₂ S.subtype j = 0 := by
  letI : IsDomain S := Function.Injective.isDomain (first S) h.inj
  letI : CharZero S := ⟨by
    intro m n e
    simpa only [map_natCast, Nat.cast_inj] using congrArg (first S) e⟩
  letI : NoZeroSMulDivisors ℕ S := ⟨by
    intro n a e
    rw [nsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).imp_left Nat.cast_eq_zero.mp⟩
  let rel (p : S[X]) := p ≠ 0 ∧ p.eval₂ (first S) x = 0
  by_cases alg : ∃ p, rel p
  swap
  · refine ⟨⟨x,0⟩,rfl,?_⟩
    intro p hp
    have e : p = 0 := by by_contra nz; exact alg ⟨p,nz,hp⟩
    rw [e,eval₂_zero]
  obtain ⟨p,⟨nz,p0⟩,small⟩ := least rel natDegree alg
  have pos : p.natDegree ≠ 0 := by
    intro e
    apply nz
    rw [eq_C_of_natDegree_eq_zero e] at p0 ⊢
    rw [eval₂_C] at p0
    rw [h.inj (p0.trans (map_zero _).symm), map_zero]
  let a := (derivative p).eval₂ (first S) x
  have an : a ≠ 0 := by
    intro ha
    have nd : derivative p ≠ 0 := mt natDegree_eq_zero_of_derivative_eq_zero pos
    exact (natDegree_derivative_lt pos).not_ge (small _ ⟨nd,ha⟩)
  let c := (p.eval₂ S.subtype ⟨x,0⟩).w
  let j : Jet := ⟨x,-c/a⟩
  have pj : p.eval₂ S.subtype j = 0 := by
    apply Jet.ext
    · rw [Jet.eval_v]
      exact p0
    · rw [Jet.eval_w]
      change c + (-c/a)*a = 0
      rw [div_mul_cancel₀ _ an, add_neg_cancel]
  refine ⟨j,rfl,?_⟩
  let bad (q : S[X]) := q.eval₂ (first S) x = 0 ∧ q.eval₂ S.subtype j ≠ 0
  suffices none : ¬∃ q, bad q by
    intro q base
    by_contra fail
    exact none ⟨q,base,fail⟩
  intro has
  obtain ⟨q,⟨q0,qj⟩,leastQ⟩ := least bad natDegree has
  have qn : q ≠ 0 := by intro e; rw [e,eval₂_zero] at qj; exact qj rfl
  have base : (reduce p q).eval₂ (first S) x = 0 := by
    simp only [reduce,eval₂_sub,eval₂_mul,q0,p0,mul_zero,zero_mul,sub_zero]
  have jet : (reduce p q).eval₂ S.subtype j ≠ 0 := by
    simp only [reduce,eval₂_sub,eval₂_mul,eval₂_C,pj,mul_zero,zero_mul,sub_zero]
    apply Jet.cancel _ qj
    exact first_ne h (mt leadingCoeff_eq_zero.mp nz)
  have rn : reduce p q ≠ 0 := by intro e; rw [e,eval₂_zero] at jet; exact jet rfl
  exact (reduce_lt nz qn (small q ⟨qn,q0⟩) rn).not_ge (leastQ _ ⟨base,jet⟩)

theorem extend (h : Coherent S) (x : ℂ) :
    ∃ T : Subring Jet, S ≤ T ∧ Coherent T ∧ ∃ u, (⟨x,u⟩ : Jet) ∈ T := by
  obtain ⟨⟨a,u⟩,he,hj⟩ := extendEval h x
  change a=x at he
  subst a
  let φ := eval₂RingHom S.subtype (⟨x,u⟩ : Jet)
  refine ⟨φ.range, ?_, ?_, u, X, eval₂_X _ _⟩
  · intro j hj
    exact ⟨C (⟨j,hj⟩ : S), eval₂_C _ _⟩
  · rintro _ ⟨p,rfl⟩ hp
    change (p.eval₂ S.subtype ⟨x,u⟩).v = 0 at hp
    rw [Jet.eval_v] at hp
    exact hj p hp

end
end WH10.Alg

#print axioms WH10.Alg.reduce_lt
#print axioms WH10.Alg.extendEval
#print axioms WH10.Alg.extend

end

-- Source WH10Derivation
section

/-! Characterization of complex algebraic numbers using derivations
compatible with complex conjugation. No continuity is asserted. -/

namespace WH10.Alg
open Polynomial Complex
open scoped ComplexConjugate
noncomputable section

structure Derives (D : ℂ → ℂ) : Prop where
  add : ∀ a b, D (a+b) = D a + D b
  mul : ∀ a b, D (a*b) = a * D b + D a * b

structure RealDer (D : ℂ → ℂ) : Prop extends Derives D where
  star : ∀ a, D (conj a) = conj (D a)

theorem maximalGraph (S : Subring Jet) (hs : Coherent S) :
    ∃ T : Subring Jet, S ≤ T ∧ Coherent T ∧ ∀ x : ℂ, ∃ u : ℂ, (⟨x,u⟩ : Jet) ∈ T := by
  let G := {T : Subring Jet | Coherent T}
  have chain : ∀ c ⊆ G, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ G, ∀ z ∈ c, z ≤ ub := by
    intro c sub hc y hy
    letI : Nonempty c := ⟨⟨y,hy⟩⟩
    let f := fun j : c => j.val
    have dir : Directed (· ≤ ·) f := by
      intro i j
      rcases hc.total i.property j.property with e|e
      · exact ⟨j,e,le_rfl⟩
      · exact ⟨i,le_rfl,e⟩
    refine ⟨⨆ i : c, f i,?_,fun z hz => le_iSup f ⟨z,hz⟩⟩
    intro a ha e
    obtain ⟨i,hi⟩ := (Subring.mem_iSup_of_directed dir).mp ha
    exact (show Coherent i.val from sub i.property) a hi e
  obtain ⟨T,st,good,max⟩ := zorn_le_nonempty₀ G chain S hs
  refine ⟨T,st,good,?_⟩
  intro x
  obtain ⟨U,tu,hu,u,hmem⟩ := extend good x
  exact ⟨u,max hu tu hmem⟩

theorem distinguish {x : ℂ} (ht : ¬ Algebraic x) :
    ∃ D : ℂ → ℂ, Derives D ∧ D x = 1 := by
  obtain ⟨S,hs,hx⟩ := initial ht
  obtain ⟨T,st,ht,existsval⟩ := maximalGraph S hs
  choose D mem using existsval
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro a b
    exact congrArg Jet.w (ht.eq (mem (a+b)) (T.add_mem (mem a) (mem b)) rfl)
  · intro a b
    exact congrArg Jet.w (ht.eq (mem (a*b)) (T.mul_mem (mem a) (mem b)) rfl)
  · exact congrArg Jet.w (ht.eq (mem x) (st hx) rfl)

variable {D : ℂ → ℂ}

theorem Derives.zero (h : Derives D) : D 0 = 0 := by
  have e := h.add 0 0
  rw [zero_add] at e
  exact add_eq_left.mp e.symm

theorem Derives.one (h : Derives D) : D 1 = 0 := by
  have e := h.mul 1 1
  rw [one_mul, one_mul, mul_one] at e
  exact add_eq_left.mp e.symm

theorem Derives.neg (h : Derives D) (a : ℂ) : D (-a) = -D a :=
  eq_neg_of_add_eq_zero_right (by rw [← h.add, add_neg_cancel,h.zero])

theorem Derives.sub (h : Derives D) (a b : ℂ) : D (a-b) = D a - D b := by
  rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]

theorem Derives.nat (h : Derives D) (n : ℕ) : D n = 0 := by
  induction n with
  | zero => rw [Nat.cast_zero,h.zero]
  | succ n ih => rw [Nat.cast_succ,h.add,h.one,ih,zero_add]

theorem Derives.power (h : Derives D) (a : ℂ) (n : ℕ) :
    D (a^(n+1)) = (n+1 : ℂ)*a^n*D a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), h.mul, ih, Nat.cast_succ, pow_succ]
    ring

theorem Derives.torsion (h : Derives D) (a : ℂ) {n : ℕ} (hn : 0 < n)
    (an : a^n=1) : D a = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have nz : a ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at an
    exact zero_ne_one an
  have e := h.power a k
  rw [an, h.one] at e
  have nz' : ((k:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero nz' (pow_ne_zero _ nz))

theorem Derives.sum {α : Type*} (h : Derives D) (s : Finset α) (f : α → ℂ) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, h.add, ih]

def twin (D : ℂ → ℂ) (x : ℂ) := conj (D (conj x))

theorem Derives.twin (h : Derives D) : Derives (Alg.twin D) := by
  constructor
  · intro a b
    simp only [Alg.twin, map_add, h.add]
  · intro a b
    simp only [Alg.twin, map_mul, h.mul, map_add, starRingEnd_self_apply]

theorem Derives.plus (h : Derives D) : RealDer (fun a => D a + Alg.twin D a) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b
    rw [h.add, h.twin.add]
    ring
  · intro a b
    rw [h.mul, h.twin.mul]
    ring
  · intro a
    simp only [Alg.twin, map_add, starRingEnd_self_apply]
    ring

theorem Derives.minus (h : Derives D) : RealDer (fun a => I * (D a - Alg.twin D a)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a b
    rw [h.add, h.twin.add]
    ring
  · intro a b
    rw [h.mul, h.twin.mul]
    ring
  · intro a
    simp only [Alg.twin, map_mul, map_sub, conj_I, starRingEnd_self_apply]
    ring

theorem algebraic_of_killed {x : ℂ} (h : ∀ D, RealDer D → D x = 0) : Algebraic x := by
  by_contra ht
  obtain ⟨D,d,e⟩ := distinguish ht
  have a := h _ d.plus
  have b := h _ d.minus
  have k := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left I_ne_zero)
  rw [← k,e] at a
  norm_num at a

end
end WH10.Alg

#print axioms WH10.Alg.maximalGraph
#print axioms WH10.Alg.distinguish
#print axioms WH10.Alg.algebraic_of_killed

end

-- Source WH10DJet
section

/-! A derivation compatible with conjugation gives a real formal jet.
The scalar connection removes the vertical derivative of the global phase. -/

namespace WH10.Alg
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x : Vec d} {δ : ℂ → ℂ}

def nabla (δ : ℂ → ℂ) (q : ℂ) (x : Vec d) (i : ZMod d) := δ (x i) - q * x i

theorem killsPhase (h : RealDer δ) (k : ZMod d) : δ (χ k) = 0 := by
  apply h.toDerives.torsion _ (NeZero.pos d)
  rw [χ, ← pow_mul, mul_comm, pow_mul, (primitive d).pow_eq_one, one_pow]

theorem dA (h : RealDer δ) {q : ℂ} (hq : conj q + q = 0)
    (x y : Vec d) (i : Label d) :
    δ (A x y i) = A x (nabla δ q y) i + A (nabla δ q x) y i := by
  simp only [A, ip, h.toDerives.sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [nabla, orb, h.mul, h.star, killsPhase h, map_sub, map_mul]
  rw [eq_neg_of_add_eq_zero_left hq]
  ring

theorem horizontal (h : RealDer δ) (x : Vec d) (n : ip x x = 1) :
    ∃ q : ℂ, conj q + q = 0 ∧ ip x (nabla δ q x) = 0 := by
  let m := fun i => δ (x i)
  let q := ip x m
  have v := dA h (q:=0) (by simp) x x 0
  have e : nabla δ 0 x = m := by funext i; simp [nabla,m]
  rw [A_zero, n, h.toDerives.one, e, A_zero, A_zero, ip_flip x m] at v
  refine ⟨q, (add_comm _ _).trans v.symm, ?_⟩
  have u := A_right x m x 1 (-q) 0
  rw [A_zero, A_zero, A_zero, n, mul_one, one_mul] at u
  change ip x ((1:ℂ) • m + (-q) • x) = q + -q at u
  rw [show nabla δ q x = (1:ℂ) • m + (-q) • x from by
    funext j
    simp [m,nabla,sub_eq_add_neg], u, add_neg_cancel]

theorem dOrth (h : RealDer δ) {q : ℂ} (hq : conj q + q = 0)
    (x : Vec d) (o : ip x (nabla δ q x) = 0) :
    ip x (nabla δ q (nabla δ q x)) = -ip (nabla δ q x) (nabla δ q x) := by
  have e := dA h hq x (nabla δ q x) 0
  rw [A_zero, o, h.toDerives.zero, A_zero, A_zero] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem dSIC (h : RealDer δ) (f : Fid x) (i : Label d) :
    δ (A x x i * conj (A x x i)) = 0 := by
  have c : δ (C d i) = 0 := by
    unfold C delta
    split <;> simp only [ofReal_natCast,h.add,h.toDerives.one,h.toDerives.nat,add_zero]
  have e := congrArg δ (f.sic i)
  rw [c, h.mul, h.add, h.toDerives.nat, h.toDerives.one, add_zero, zero_mul, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

theorem scalarJet (h : RealDer δ) (a l b : ℂ) (r : ℝ) (nz : r ≠ 0)
    (const : δ (a*conj a) = 0)
    (first : δ a = r*l)
    (second : δ (δ a) = 2*(r:ℂ)^2*b) :
    2*(l * conj a).re = 0 ∧ normSq l + 2*(b * conj a).re = 0 := by
  have e := congrArg δ const
  rw [h.mul, h.star, h.add, h.mul, h.mul, h.star, h.toDerives.zero] at e
  rw [h.mul, h.star] at const
  have one := congrArg Complex.re const
  rw [h.star,second] at e
  have two := congrArg Complex.re e
  simp only [first, mul_re, mul_im, conj_re, conj_im, add_re,
    ofReal_re, ofReal_im, zero_re, re_ofNat, im_ofNat, sq] at one two
  constructor
  · apply mul_left_cancel₀ nz
    rw [mul_zero]
    simp only [mul_re, conj_re, conj_im]
    linarith only [one]
  · apply mul_left_cancel₀ (show 2*r^2 ≠ (0:ℝ) from mul_ne_zero (by norm_num) (pow_ne_zero _ nz))
    rw [mul_zero]
    simp only [normSq_apply, mul_re, conj_re, conj_im]
    linarith only [two]

end
end WH10.Alg

#print axioms WH10.Alg.dA
#print axioms WH10.Alg.horizontal
#print axioms WH10.Alg.dOrth
#print axioms WH10.Alg.scalarJet

end

-- Source WH10DNormalize
section

/-! Convert a nonvertical algebraic derivative into a normalized forbidden jet. -/
namespace WH10.Alg
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x v w : Vec d} {δ : ℂ → ℂ}

theorem normalized (n : ip x x = 1) (o : ip x v = 0) (nz : v ≠ 0)
    (ow : ip x w = -ip v v) :
    ∃ (r : ℝ) (z : dirs x) (b : Vec d), r ≠ 0 ∧ ip x b = 0 ∧
      v = (r:ℂ) • z.val ∧ w = (2 * (r:ℂ)^2) • b + (-((r:ℂ)^2)) • x := by
  obtain ⟨z,pos,eq⟩ := polar x v o nz
  let r := Real.sqrt (mass v)
  have rn : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
  have sq : (r:ℂ)^2 = ip v v := by
    rw [← ofReal_pow, Real.sq_sqrt (mass_nn _), mass_ip]
  let a := 2 * (r:ℂ)^2
  have na : a ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ rn)
  let b := a⁻¹ • (w + (r:ℂ)^2 • x)
  refine ⟨r,z,b,pos.ne',?_,eq,?_⟩
  · have ort := A_right x w x 1 ((r:ℂ)^2) 0
    rw [A_zero,A_zero,A_zero,one_smul,one_mul,n,mul_one,ow,← sq,neg_add_cancel] at ort
    have scale := ip_scale x (w+(r:ℂ)^2 • x) 1 a⁻¹
    rw [one_smul,ort,mul_zero] at scale
    exact scale
  · change w = a • (a⁻¹ • (w+(r:ℂ)^2 • x)) + (-((r:ℂ)^2)) • x
    rw [smul_smul,mul_inv_cancel₀ na,one_smul,neg_smul,add_neg_cancel_right]

theorem A_sleft (x y : Vec d) (c : ℂ) (i : Label d) :
    A (c • x) y i = conj c * A x y i := by
  simpa only [one_smul,mul_one] using A_scale x y c 1 i

theorem A_sright (x y : Vec d) (c : ℂ) (i : Label d) :
    A x (c • y) i = c * A x y i := by
  simpa only [one_smul,map_one,one_mul] using A_scale x y 1 c i

theorem jetTest (h : RealDer δ) (f : Fid x)
    (one : ∀ i, δ (A x x i) = A x v i + A v x i)
    (two : ∀ i, δ (δ (A x x i)) = A x w i + A v v i + (A v v i + A w x i))
    {r : ℝ} {z b : Vec d} (rn : r ≠ 0) (ev : v = (r:ℂ) • z)
    (ew : w = (2 * (r:ℂ)^2) • b + (-((r:ℂ)^2)) • x) (i : Label d) :
    Lin x z i = 0 ∧ Lin x b i + Quad x z i = 0 := by
  have first : δ (A x x i) = (r:ℂ) * (A x z i + A z x i) := by
    rw [one,ev,A_sleft,A_sright,conj_ofReal,mul_add]
  have second : δ (δ (A x x i)) = 2*(r:ℂ)^2 *
      (A x b i + A b x i + (A z z i-A x x i)) := by
    rw [two,ev,ew,A_right,A_left,A_scale,conj_ofReal]
    simp only [map_mul,map_pow,map_neg,conj_ofReal,map_ofNat]
    ring
  obtain ⟨a,e⟩ := scalarJet h _ _ _ r rn (dSIC h f i) first second
  refine ⟨a,?_⟩
  rw [add_mul _ (A z z i - _),add_re] at e
  unfold Lin Quad linearCoeff quadCoeff
  linarith only [e]

theorem vertical (h : RealDer δ) (f : Fid x) (big : 1 < d) (ne : d ≠ 3) :
    ∃ q : ℂ, conj q + q = 0 ∧ ∀ j, δ (x j) = q * x j := by
  obtain ⟨q,hq,o⟩ := horizontal h x f.unit
  refine ⟨q,hq,?_⟩
  by_cases e : nabla δ q x = 0
  · intro j
    exact sub_eq_zero.mp (congrFun e j)
  obtain ⟨r,z,b,rn,ob,ev,ew⟩ := normalized f.unit o e (dOrth h hq x o)
  have two (i : Label d) :
      δ (δ (A x x i)) = A x (nabla δ q (nabla δ q x)) i +
      A (nabla δ q x) (nabla δ q x) i +
      (A (nabla δ q x) (nabla δ q x) i + A (nabla δ q (nabla δ q x)) x i) := by
    rw [dA h hq,h.add,dA h hq,dA h hq]
  have jet := jetTest h f (dA h hq x x) two rn ev ew
  have t : Tangent x z.val := ⟨z.property.2,z.property.1,fun i => (jet i).1⟩
  exact False.elim (f.noSecondOrder t big ne b ob (fun i => (jet i).2))

end
end WH10.Alg

#print axioms WH10.Alg.normalized
#print axioms WH10.Alg.jetTest
#print axioms WH10.Alg.vertical

end

-- Source WH10Algebraic
section

/-! Algebraicity of projectors, projective coordinates, and a unit representative
for every fiducial line outside dimension three. -/

namespace WH10.Alg
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x : Vec d} {δ : ℂ → ℂ}

theorem projected (h : RealDer δ) (f : Fid x) (ne : d ≠ 3) (i j : ZMod d) :
    δ (x i * conj (x j)) = 0 := by
  by_cases e : d = 1
  · subst d
    have q := f.unit
    rw [ip, Fintype.sum_unique] at q
    rw [Subsingleton.elim i default, Subsingleton.elim j default, mul_comm, q, h.toDerives.one]
  have pos := NeZero.pos d
  obtain ⟨q,hq,dv⟩ := vertical h f (by omega) ne
  rw [h.mul,h.star,dv,dv,map_mul,eq_neg_of_add_eq_zero_left hq]
  ring

theorem projector_algebraic (f : Fid x) (ne : d ≠ 3) (i j : ZMod d) :
    Algebraic (x i * conj (x j)) :=
  algebraic_of_killed (fun _ h => projected h f ne i j)

theorem deriv_div (h : Derives δ) {a b : ℂ} (ha : δ a = 0) (hb : δ b = 0) :
    δ (a/b) = 0 := by
  by_cases nb : b = 0
  · rw [nb,div_zero,h.zero]
  have e := h.mul (a/b) b
  rw [div_mul_cancel₀ _ nb,ha,hb,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e.symm).resolve_right nb

theorem ratio_algebraic (f : Fid x) (ne : d ≠ 3) (i j : ZMod d) (nz : x j ≠ 0) :
    Algebraic (x i / x j) := by
  apply algebraic_of_killed
  intro δ h
  have e := deriv_div h.toDerives (projected h f ne i j) (projected h f ne j j)
  rw [mul_div_mul_right _ _ (by simpa using nz : conj (x j) ≠ 0)] at e
  exact e

theorem rep_algebraic (f : Fid x) (ne : d ≠ 3) :
    ∃ y : Vec d, line y = line x ∧ ip y y = 1 ∧ ∀ i, Algebraic (y i) := by
  obtain ⟨j,nz⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact f.nonzero (funext h)
  let t := (Real.sqrt (normSq (x j)) : ℂ)
  have nt : t ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (normSq_pos.mpr nz)).ne'
  have ct : conj t = t := conj_ofReal _
  have tp : t*t = x j * conj (x j) := by
    unfold t
    rw [← ofReal_mul, Real.mul_self_sqrt (normSq_nonneg _), mul_conj]
  let a := conj (x j)/t
  have na : a ≠ 0 := div_ne_zero (by simpa using nz) nt
  refine ⟨a • x, line_smul x a na, ?_, ?_⟩
  · rw [ip_scale,f.unit,mul_one]
    unfold a
    rw [map_div₀, starRingEnd_self_apply, ct, div_mul_div_comm, tp, div_self (mul_ne_zero nz
      (by simpa using nz))]
  · intro i
    apply algebraic_of_killed
    intro δ h
    have e := h.mul t t
    rw [tp, projected h f ne] at e
    have dt : δ t = 0 := by
      have prod : (2*t) * δ t = 0 := by rw [e]; ring
      exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by norm_num) nt)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    unfold a
    rw [← mul_div_assoc]
    exact deriv_div h.toDerives (projected h f ne i j) dt

end
end WH10.Alg

#print axioms WH10.Alg.projector_algebraic
#print axioms WH10.Alg.ratio_algebraic
#print axioms WH10.Alg.rep_algebraic

end

-- Source WH10Metric
section

/-! Exact squared distances on projective lines, and the forward error
estimate on the unit sphere. No fiducial is assumed for the distance identities. -/

namespace WH10
open Finset Complex Audit09 Filter
open scoped ComplexConjugate Topology
noncomputable section

variable {d : ℕ} [NeZero d] {x y : Vec d}

def idealPower (i : Label d) : ℝ := if i=0 then 1 else 1 / ((d:ℝ)+1)
def errorVec (x : Vec d) (i : Label d) := normSq (A x x i) - idealPower i
def loss (x y : Vec d) : ℝ := 1 - normSq (ip x y)
def projector (x : Vec d) (i : Label d) := x i.1 * conj (x i.2)

theorem Fid.power (h : Fid x) (i : Label d) : normSq (A x x i) = idealPower i := by
  by_cases e : i = 0
  · simp [e, idealPower, A_zero, h.unit]
  rw [idealPower,if_neg e]
  exact (off_iff h.unit).mp h _ e

theorem error_zero (u : ip x x = 1) : ‖errorVec x‖ = 0 ↔ Fid x := by
  rw [norm_eq_zero]
  constructor
  · intro h
    apply (off_iff u).mpr
    intro i hi
    have e := congrFun h i
    rw [errorVec,idealPower,if_neg hi,Pi.zero_apply] at e
    exact sub_eq_zero.mp e
  · intro h
    funext i
    rw [errorVec,h.power,sub_self,Pi.zero_apply]

theorem contError (d : ℕ) [NeZero d] : Continuous (fun x : Vec d => ‖errorVec x‖) := by
  apply Continuous.norm
  apply continuous_pi
  intro i
  exact (continuous_normSq.comp (contA continuous_id continuous_id i)).sub continuous_const

theorem contLoss (y : Vec d) : Continuous (fun x => loss x y) :=
  continuous_const.sub (continuous_normSq.comp (contIP continuous_id continuous_const))

theorem crossProjector (x y : Vec d) :
    (∑ i, projector x i * conj (projector y i)) = ↑(normSq (ip x y)) := by
  rw [normSq_eq_conj_mul_self, Fintype.sum_prod_type, ip, map_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [projector,map_mul,starRingEnd_self_apply]
  ring

theorem scalarDistance {ι : Type*} [Fintype ι] (u v : ι → ℂ) (d t : ℝ)
    (uu : (∑ i, u i * conj (u i)) = (d:ℂ)) (vv : (∑ i, v i * conj (v i)) = (d:ℂ))
    (uv : (∑ i, u i * conj (v i)) = (d:ℂ)*t) :
    (∑ i, normSq (u i-v i)) = 2*d*(1-t) := by
  have a : ∑ i, normSq (u i) = d := by
    apply ofReal_injective
    simpa only [ofReal_sum,mul_conj] using uu
  have b : ∑ i, normSq (v i) = d := by
    apply ofReal_injective
    simpa only [ofReal_sum,mul_conj] using vv
  have c : ∑ i, (u i*conj (v i)).re = d*t := by
    rw [← re_sum, uv,re_ofReal_mul,ofReal_re]
  simp only [normSq_sub,sum_sub_distrib,sum_add_distrib,← mul_sum,a,b,c]
  ring

/-- Twice the loss is the squared Frobenius distance between the unit
rank-one projectors. -/
theorem projectorDistance (ux : ip x x = 1) (uy : ip y y = 1) :
    (∑ i, normSq (projector x i - projector y i)) = 2*loss x y := by
  have p := scalarDistance (projector x) (projector y) 1 (normSq (ip x y))
    (by rw [crossProjector,ux,normSq_one]) (by rw [crossProjector,uy,normSq_one])
    (by rw [crossProjector,ofReal_one,one_mul])
  rw [mul_one] at p
  exact p

theorem loss_nonneg (ux : ip x x = 1) (uy : ip y y = 1) : 0 ≤ loss x y := by
  have h := sum_nonneg (s:=univ) (fun i _ => normSq_nonneg (projector x i - projector y i))
  rw [projectorDistance ux uy] at h
  linarith

theorem loss_le_one (x y : Vec d) : loss x y ≤ 1 :=
  sub_le_self _ (normSq_nonneg _)

theorem overlapDistance (ux : ip x x = 1) (uy : ip y y = 1) :
    (∑ i, normSq (A x x i - A y y i)) = 2*d*loss x y := by
  apply scalarDistance (A x x) (A y y) d (normSq (ip x y))
  · simp [mixedSum,ux]
  · simp [mixedSum,uy]
  · rw [mixedSum,mul_assoc,mul_conj,ofReal_natCast]

theorem unitOverlap (ux : ip x x = 1) (i : Label d) : ‖A x x i‖ ≤ 1 := by
  have p := loss_nonneg ux (orb_unit ux i)
  rw [Complex.norm_def,Real.sqrt_le_iff,one_pow]
  exact ⟨zero_le_one,sub_nonneg.mp p⟩

theorem scalarLip (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |normSq a - normSq b|^2 ≤ 4 * normSq (a-b) := by
  have v := abs_norm_sub_norm_le a b
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq,normSq_eq_norm_sq,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm (_+_) |‖a‖-‖b‖|]
  have e : |‖a‖-‖b‖| * (‖a‖+‖b‖) ≤ 2*‖a-b‖ := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul v (by linarith) (by positivity) (norm_nonneg _)
  calc
    _ ≤ (2*‖a-b‖)^2 := pow_le_pow_left₀ (by positivity) e _
    _ = _ := by ring

/-- A global bound in the opposite direction to the quadratic estimate.
The constant is explicit for the unit sphere in every dimension. -/
theorem Fid.forwardBound (h : Fid x) (uy : ip y y = 1) :
    ‖errorVec y‖^2 ≤ 8*d*loss x y := by
  have e : 0 ≤ 8*(d:ℝ)*loss x y :=
    mul_nonneg (by positivity) (loss_nonneg h.unit uy)
  suffices q : ‖errorVec y‖ ≤ Real.sqrt (8*d*loss x y) by
    exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans_eq (Real.sq_sqrt e)
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have u := scalarLip (A x x i) (A y y i) (unitOverlap h.unit i) (unitOverlap uy i)
  rw [h.power,abs_sub_comm] at u
  have w := single_le_sum (f:=fun i => normSq (A x x i - A y y i))
    (fun j _ => normSq_nonneg _) (mem_univ i)
  rw [overlapDistance h.unit uy] at w
  rw [Real.norm_eq_abs]
  exact (Real.le_sqrt (abs_nonneg _) e).mpr (u.trans (by linarith))

end
end WH10

#print axioms WH10.projectorDistance
#print axioms WH10.overlapDistance
#print axioms WH10.Fid.forwardBound

end

-- Source WH10Global
section

/-! A global error bound on the physical unit sphere, and the alternative of
a uniform residual gap if the fiducial set is empty. -/

namespace WH10
open Finset Complex Audit09 Filter
open scoped ComplexConjugate Topology
noncomputable section

variable {d : ℕ} [NeZero d] {x y : Vec d}

theorem chartMass (ux : ip x x = 1) (uy : ip y y = 1) (nz : ip x y ≠ 0) :
    1 + mass (chart x y) = (normSq (ip x y))⁻¹ := by
  let v := chart x y
  have o : ip x v = 0 := by
    have e := A_right x y x (ip x y)⁻¹ (-1) 0
    simp only [A_zero, neg_one_smul, ← sub_eq_add_neg, ux, inv_mul_cancel₀ nz,
      mul_one, sub_self] at e
    exact e
  have p := A_line x v 1 0
  simp only [A_zero,ofReal_one,one_smul,ux,o,flip_zero o,one_mul,one_pow,add_zero] at p
  have e : x + v = (ip x y)⁻¹ • y := add_sub_cancel _ _
  rw [e,ip_scale,uy,mul_one,← normSq_eq_conj_mul_self,normSq_inv] at p
  apply ofReal_injective
  rw [ofReal_add,ofReal_one,mass_ip]
  exact p.symm

theorem chartDominates (ux : ip x x = 1) (uy : ip y y = 1) (nz : ip x y ≠ 0) :
    loss x y ≤ mass (chart x y) := by
  have e := congrArg (· * normSq (ip x y)) (chartMass ux uy nz)
  dsimp only at e
  rw [inv_mul_cancel₀ (normSq_pos.mpr nz).ne',add_mul,one_mul] at e
  have nn := loss_nonneg ux uy
  have b := mul_le_of_le_one_right (mass_nn (chart x y)) (sub_nonneg.mp nn)
  unfold loss
  linarith

theorem loss_zero_iff (ux : ip x x = 1) (uy : ip y y = 1) :
    loss x y = 0 ↔ line x = line y := by
  constructor
  · intro h
    have e : normSq (ip x y) = 1 := (sub_eq_zero.mp h).symm
    have nz : ip x y ≠ 0 := normSq_pos.mp (e.symm ▸ zero_lt_one)
    have m := chartMass ux uy nz
    rw [e,inv_one] at m
    have c := (mass_eq_zero _).mp (add_eq_left.mp m)
    have eq := sub_eq_zero.mp c
    rw [← line_smul y _ (inv_ne_zero nz), eq]
  · intro h
    obtain ⟨a,ha,na⟩ := unitFactor ux uy h
    have p := ip_scale x x 1 a
    rw [one_smul,map_one,one_mul,ux,mul_one,ha] at p
    rw [loss,p,na,sub_self]

theorem Fid.chartError (h : Fid x) (uy : ip y y = 1) (nz : ip x y ≠ 0)
    (i : Label d) : Phi x (chart x y) i * normSq (A x x i) = errorVec y i := by
  have cv : x + chart x y = (ip x y)⁻¹ • y := add_sub_cancel _ _
  have mul : normSq (A (x+chart x y) (x+chart x y) i) =
      (1+mass (chart x y))^2 * normSq (A y y i) := by
    rw [cv, A_scale, normSq_mul, normSq_mul, normSq_conj, normSq_inv,
        chartMass h.unit uy nz, sq]
  have nn := mass_nn (chart x y)
  have pd : 0 < (1+mass (chart x y))^2 := by positivity
  rw [Phi_formula, mul, mul_div_mul_left _ _ pd.ne', sub_mul,
    div_mul_cancel₀ _ (h.overlapBounds i).1.ne', one_mul, h.power]
  rfl

theorem Fid.errorCompare (h : Fid x) (uy : ip y y = 1) (nz : ip x y ≠ 0) :
    ‖Phi x (chart x y)‖ ≤ ((d:ℝ)+1) * ‖errorVec y‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have law : 1 ≤ ((d:ℝ)+1)*normSq (A x x i) := by
    rw [h.power,idealPower]
    split
    · simp
    · rw [mul_one_div_cancel (by positivity : (d:ℝ)+1 ≠ 0)]
  rw [Real.norm_eq_abs]
  calc
    _ ≤ |Phi x (chart x y) i| * (((d:ℝ)+1) * normSq (A x x i)) :=
      le_mul_of_one_le_right (abs_nonneg _) law
    _ = ((d:ℝ)+1) * |errorVec y i| := by
      rw [← h.chartError uy nz,abs_mul,abs_of_pos (h.overlapBounds i).1]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm _ _

/-- Either a residual is at least c or it controls squared projective
distance to some exact fiducial. -/
def controls (c : ℝ) (y : Vec d) : Prop :=
  c ≤ ‖errorVec y‖ ∨ ∃ x, Fid x ∧ c * loss x y ≤ ‖errorVec y‖

theorem controls_mono {a b : ℝ} (le : a ≤ b) (uy : ip y y = 1)
    (h : controls b y) : controls a y := by
  rcases h with p | ⟨x,hx,p⟩
  · exact Or.inl (le.trans p)
  · exact Or.inr ⟨x,hx,(mul_le_mul_of_nonneg_right le (loss_nonneg hx.unit uy)).trans p⟩

theorem localControl (big : 1 < d) (ne : d ≠ 3) (ux : ip x x = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ip y y = 1 → controls c y := by
  by_cases h : Fid x
  · obtain ⟨c,ε,hc,he,bound⟩ := h.relativeBound big ne
    have pd : 0 < (d:ℝ)+1 := by positivity
    refine ⟨c / (d+1),by positivity,?_⟩
    have cp : Continuous (fun y => ip x y) := contIP continuous_const continuous_id
    have nz : ip x x ≠ 0 := ux.trans_ne one_ne_zero
    have cv : ContinuousAt (chart x) x :=
      ((cp.continuousAt.inv₀ nz).smul continuousAt_id).sub continuousAt_const
    have f : ContinuousAt (fun y => Real.sqrt (mass (chart x y))) x :=
      Real.continuous_sqrt.continuousAt.comp (contMass.continuousAt.comp cv)
    have lim : Real.sqrt (mass (chart x x)) < ε := by
      rw [h.chartOrigin,(mass_eq_zero _).mpr rfl,Real.sqrt_zero]
      exact he
    have n : {y | ip x y ≠ 0} ∈ 𝓝 x := (isOpen_ne_fun cp continuous_const).mem_nhds nz
    have m : {y | Real.sqrt (mass (chart x y)) < ε} ∈ 𝓝 x := f (Iio_mem_nhds lim)
    filter_upwards [n,m] with y yn small uy
    refine Or.inr ⟨x,h,?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ pd, mul_comm ‖errorVec y‖]
    exact (mul_le_mul_of_nonneg_left (chartDominates ux uy yn) hc.le).trans
      ((bound _ (h.chartHoriz yn) small).trans (h.errorCompare uy yn))
  · have nz : ‖errorVec x‖ ≠ 0 := mt (error_zero ux).mp h
    have pos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm nz)
    refine ⟨‖errorVec x‖/2, by positivity, ?_⟩
    have near : ∀ᶠ y in 𝓝 x, ‖errorVec x‖ / 2 < ‖errorVec y‖ :=
      ((contError d).tendsto x).eventually (lt_mem_nhds (half_lt_self pos))
    exact near.mono (fun _ hy _ => Or.inl hy.le)

theorem globalControl (d : ℕ) [NeZero d] (ne : d ≠ 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Vec d, ip y y = 1 → controls c y := by
  by_cases e : d = 1
  · subst d
    refine ⟨1,by norm_num,?_⟩
    intro y uy
    have h : Fid y := (off_iff uy).mpr fun i nz => False.elim (nz (Subsingleton.elim _ _))
    exact Or.inr ⟨y,h,by rw [(loss_zero_iff uy uy).mpr rfl,mul_zero]; exact norm_nonneg _⟩
  have pos := NeZero.pos d
  let s := {x : Vec d | ip x x = 1}
  have local' (x : s) := localControl (x:=x.val) (by omega) ne x.property
  choose c cp covers using local'
  obtain ⟨f,hf⟩ := (compactUnit d).elim_nhds_subcover'
    (fun x hx => {y | ip y y = 1 → controls (c ⟨x,hx⟩) y}) (fun x hx => covers ⟨x,hx⟩)
  by_cases fn : f.Nonempty
  · obtain ⟨i,_,mi⟩ := f.exists_min_image c fn
    refine ⟨c i,cp i,?_⟩
    intro y uy
    obtain ⟨j,hj,b⟩ := Set.mem_iUnion₂.mp (hf uy)
    exact controls_mono (mi j hj) uy (b uy)
  · refine ⟨1,by norm_num,?_⟩
    intro y uy
    obtain ⟨j,hj,_⟩ := Set.mem_iUnion₂.mp (hf uy)
    exact False.elim (fn ⟨j,hj⟩)

/-- The nearest fiducial exists whenever the physical locus is nonempty.
The same positive constant works everywhere on the unit sphere. -/
theorem closestBound (d : ℕ) [NeZero d] (ne : d ≠ 3) (ex : ∃ x : Vec d, Fid x) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Vec d, ip y y = 1 → ∃ x, Fid x ∧
      (∀ w, Fid w → loss x y ≤ loss w y) ∧
      c * loss x y ≤ ‖errorVec y‖ ∧ ‖errorVec y‖^2 ≤ 8*d*loss x y := by
  obtain ⟨c,hc,bound⟩ := globalControl d ne
  refine ⟨c,hc,?_⟩
  intro y uy
  obtain ⟨x,hx,m⟩ := (compactFid d).exists_isMinOn ex (contLoss y).continuousOn
  change Fid x at hx
  refine ⟨x,hx,fun _ hw => m hw,?_,hx.forwardBound uy⟩
  rcases bound y uy with h | ⟨w,hw,h⟩
  · exact (mul_le_of_le_one_right hc.le (loss_le_one x y)).trans h
  · exact (mul_le_mul_of_nonneg_left (m hw) hc.le).trans h

theorem emptyGap (d : ℕ) [NeZero d] (ne : d ≠ 3) (empty : ¬∃ x : Vec d, Fid x) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Vec d, ip y y = 1 → c ≤ ‖errorVec y‖ := by
  obtain ⟨c,hc,bound⟩ := globalControl d ne
  refine ⟨c,hc,?_⟩
  intro y uy
  rcases bound y uy with h | ⟨x,hx,_⟩
  · exact h
  · exact False.elim (empty ⟨x,hx⟩)

end
end WH10

#print axioms WH10.loss_zero_iff
#print axioms WH10.Fid.errorCompare
#print axioms WH10.globalControl
#print axioms WH10.closestBound
#print axioms WH10.emptyGap

end

-- Source WH10Count
section

/-! Disjointness and exact line count for the fixed cyclic WH group,
before any further geometric quotient. -/

namespace WH10
open Audit09
noncomputable section

variable {d : ℕ} [NeZero d] {S T : Set (Submodule ℂ (Vec d))}

theorem mem_cyclic_iff : S ∈ cyclicSICs d ↔ Geometric S := by
  rw [← geometric_eq]
  rfl

theorem uniqueSet (hs : S ∈ cyclicSICs d) (ht : T ∈ cyclicSICs d)
    {L : Submodule ℂ (Vec d)} (hL : L ∈ S) (hL' : L ∈ T) : S = T := by
  have a := mem_cyclic_iff.mp hs
  have b := mem_cyclic_iff.mp ht
  obtain ⟨x, ux, rfl⟩ := a.reps L hL
  exact (a.cover ux hL).trans (b.cover ux hL').symm

theorem uniqueOrbit (d : ℕ) [NeZero d] {L : Submodule ℂ (Vec d)} :
    L ∈ fidLines d ↔ ∃! S, S ∈ cyclicSICs d ∧ L ∈ S := by
  rw [← union_cyclicSICs, Set.mem_sUnion]
  constructor
  · rintro ⟨S,hS,hL⟩
    exact ⟨S,⟨hS,hL⟩,fun _ h => uniqueSet h.1 hS h.2 hL⟩
  · rintro ⟨S,h,_⟩
    exact ⟨S,h⟩

theorem countSubfamily (s : Set (Set (Submodule ℂ (Vec d)))) (fin : s.Finite)
    (sub : s ⊆ cyclicSICs d) : (⋃₀ s).ncard = d^2 * s.ncard := by
  induction s,fin using Set.Finite.induction_on with
  | empty => simp
  | @insert a s an fin ih =>
    have ha := sub (Set.mem_insert _ _)
    have hs : s ⊆ cyclicSICs d := (Set.subset_insert _ _).trans sub
    have dis : Disjoint a (⋃₀ s) := by
      apply Set.disjoint_left.mpr
      intro L hl hm
      obtain ⟨b,hb,hbL⟩ := Set.mem_sUnion.mp hm
      exact an ((uniqueSet ha (hs hb) hl hbL).symm ▸ hb)
    have f (u) (hu : u ∈ cyclicSICs d) : u.Finite := by
      obtain ⟨x,_,rfl⟩ := hu
      exact Set.finite_range _
    rw [Set.sUnion_insert, Set.ncard_union_eq dis (f a ha) (fin.sUnion
      fun u hu => f u (hs hu)), (mem_cyclic_iff.mp ha).size, ih hs,
      Set.ncard_insert_of_notMem an fin]
    ring

theorem lineCount (d : ℕ) [NeZero d] (ne : d ≠ 3) :
    (fidLines d).ncard = d^2 * {S : Set (Submodule ℂ (Vec d)) | Geometric S}.ncard := by
  rw [geometric_eq, ← union_cyclicSICs]
  exact countSubfamily _ (finiteCyclicSICs d ne) (Set.Subset.refl _)

/-- Any classification function on unordered line sets has finite image.
This includes the canonical map to a quotient by an equivalence relation. -/
theorem finiteClasses {α : Type*} (q : Set (Submodule ℂ (Vec d)) → α) (ne : d ≠ 3) :
    (q '' {S | Geometric S}).Finite :=
  ((geometric_boundedness d).mpr ne).image q

end
end WH10

#print axioms WH10.uniqueOrbit
#print axioms WH10.countSubfamily
#print axioms WH10.lineCount
#print axioms WH10.finiteClasses

end

-- Source WH10Representative
section

/-! Algebraicity for every representative. The phase-invariant quantities
are defined even when the representative is itself nonalgebraic.
A chosen real nonzero coordinate fixes the unit representative up to sign. -/

namespace WH10.Alg
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x y : Vec d} {δ : ℂ → ℂ}

theorem anchor (f : Fid x) (ne : d ≠ 3) {j : ZMod d}
    (nz : x j ≠ 0) (real : conj (x j) = x j) (i : ZMod d) :
    Algebraic (x i) := by
  apply algebraic_of_killed
  intro δ h
  have e := projected h f ne j j
  rw [real,h.mul] at e
  have z : δ (x j) = 0 := by
    have q : (2*x j)*δ (x j) = 0 := by rw [← e]; ring
    exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero (by norm_num) nz)
  have p := projected h f ne i j
  rw [real,h.mul,z,mul_zero,zero_add] at p
  exact (mul_eq_zero.mp p).resolve_right nz

/-- All representatives of a fiducial line have derivative along that line.
The scalar may have nonzero real part for a nonunit representative. -/
theorem rayDerivative (h : RealDer δ) (ne : d ≠ 3) (hx : line x ∈ fidLines d) :
    ∃ q : ℂ, ∀ i, δ (x i) = q * x i := by
  obtain ⟨y,f,e⟩ := hx
  obtain ⟨a,ha⟩ := line_factor e
  have ny := Fid.nonzero f
  obtain ⟨j,nz⟩ : ∃ j, y j ≠ 0 := by
    by_contra! p
    exact ny (funext p)
  have nz' : conj (y j) ≠ 0 := by simpa using nz
  let r := -δ (conj (y j)) / conj (y j)
  have coord (i : ZMod d) : δ (y i) = r*y i := by
    have q := projected h f ne i j
    rw [h.mul] at q
    apply mul_right_cancel₀ nz'
    rw [eq_neg_of_add_eq_zero_right q,mul_right_comm r, show r*conj (y j) =
      -δ (conj (y j)) from div_mul_cancel₀ _ nz']
    ring
  by_cases z : a = 0
  · rw [← ha,z,zero_smul]
    exact ⟨0,fun i => by simp [h.toDerives.zero]⟩
  refine ⟨r + δ a/a,?_⟩
  intro i
  rw [← ha,Pi.smul_apply,smul_eq_mul,h.mul,coord,add_mul,← mul_assoc (δ a / a),
    div_mul_cancel₀ _ z]
  ring

theorem derivativeQuotient (h : Derives δ) {a b s t : ℂ}
    (ha : δ a = s*a) (hb : δ b = t*b) : δ (a/b) = (s-t) * (a/b) := by
  by_cases nz : b = 0
  · rw [nz,div_zero,h.zero,mul_zero]
  have e := h.mul (a/b) b
  rw [div_mul_cancel₀ _ nz,ha,hb,mul_left_comm (a/b),div_mul_cancel₀ _ nz] at e
  apply mul_right_cancel₀ nz
  rw [mul_assoc (s-t), div_mul_cancel₀ _ nz, sub_mul]
  exact eq_sub_of_add_eq' e.symm

theorem derivativeIP (h : RealDer δ) {s t : ℂ}
    (hx : ∀ i, δ (x i) = s*x i) (hy : ∀ i, δ (y i) = t*y i) :
    δ (ip x y) = (conj s + t)*ip x y := by
  rw [ip,h.toDerives.sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [h.mul,h.star,hx,hy,map_mul]
  ring

theorem rayProjector (hx : line x ∈ fidLines d) (ne : d ≠ 3) (i j : ZMod d) :
    Algebraic (x i * conj (x j) / ip x x) := by
  apply algebraic_of_killed
  intro δ h
  obtain ⟨q,e⟩ := rayDerivative h ne hx
  have num : δ (x i * conj (x j)) = (conj q + q) * (x i * conj (x j)) := by
    rw [h.mul,h.star,e,e,map_mul]
    ring
  rw [derivativeQuotient h.toDerives num (derivativeIP h e e),sub_self,zero_mul]

theorem rayRatio (hx : line x ∈ fidLines d) (ne : d ≠ 3) (i j : ZMod d) :
    Algebraic (x i / x j) := by
  apply algebraic_of_killed
  intro δ h
  obtain ⟨_,e⟩ := rayDerivative h ne hx
  rw [derivativeQuotient h.toDerives (e i) (e j),sub_self,zero_mul]

theorem rayOverlap (hx : line x ∈ fidLines d) (ne : d ≠ 3) (w : Label d) :
    Algebraic (A x x w / ip x x) := by
  apply algebraic_of_killed
  intro δ h
  obtain ⟨q,e⟩ := rayDerivative h ne hx
  have eo (i : ZMod d) : δ (orb x w i) = q*orb x w i := by
    rw [orb,h.mul,e,killsPhase h]
    ring
  rw [A,derivativeQuotient h.toDerives (derivativeIP h e eo) (derivativeIP h e e),
    sub_self,zero_mul]

end
end WH10.Alg

#print axioms WH10.Alg.anchor
#print axioms WH10.Alg.rayDerivative
#print axioms WH10.Alg.rayProjector
#print axioms WH10.Alg.rayRatio
#print axioms WH10.Alg.rayOverlap

end

-- Source WH10Cycles
section

/-! Displaced Bargmann products over arbitrary finite disjoint cycles of
physical lines, possibly taken from different SICs. No phase choices. -/

namespace WH10.Alg
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*} {δ : ℂ → ℂ}

theorem derivativeProduct (h : Derives δ) (s : Finset ι) (q z : ι → ℂ)
    (e : ∀ i, δ (z i) = q i * z i) :
    δ (∏ i ∈ s, z i) = (∑ i ∈ s, q i) * (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,h.mul,e,ih]
    ring

variable [Fintype ι] {d : ℕ} [NeZero d]

def cycles (v : ι → Vec d) (σ : Equiv.Perm ι) (w : ι → Label d) : ℂ :=
  ∏ i, (A (v i) (v (σ i)) (w i) / ip (v i) (v i))

theorem cycles_invariant (v : ι → Vec d) (σ : Equiv.Perm ι) (w : ι → Label d)
    (a : ι → ℂ) (nz : ∀ i, a i ≠ 0) :
    cycles (fun i => a i • v i) σ w = cycles v σ w := by
  have p (i : ι) : A (a i • v i) (a (σ i) • v (σ i)) (w i) / ip (a i • v i) (a i • v i) =
      (a (σ i) / a i) * (A (v i) (v (σ i)) (w i) / ip (v i) (v i)) := by
    rw [A_scale,ip_scale,mul_assoc,mul_assoc (conj (a i)),mul_div_mul_left _ _
      (by simpa using nz i : conj (a i) ≠ 0),div_mul_div_comm]
  unfold cycles
  simp_rw [p]
  rw [prod_mul_distrib,prod_div_distrib,Equiv.prod_comp σ a,
    div_self (prod_ne_zero_iff.mpr (fun i _ => nz i)),one_mul]

/-- Every such phase-invariant product is algebraic, including products
with individual vanishing overlap entries. -/
theorem cycles_algebraic (ne : d ≠ 3) (v : ι → Vec d) (hv : ∀ i, line (v i) ∈ fidLines d)
    (σ : Equiv.Perm ι) (w : ι → Label d) : Algebraic (cycles v σ w) := by
  apply algebraic_of_killed
  intro δ h
  choose q e using fun i => rayDerivative h ne (hv i)
  let z (i : ι) := A (v i) (v (σ i)) (w i) / ip (v i) (v i)
  have f (i : ι) : δ (z i) = (q (σ i) - q i)*z i := by
    have eo (j : ZMod d) : δ (orb (v (σ i)) (w i) j) = q (σ i)*orb (v (σ i)) (w i) j := by
      rw [orb,h.mul,e,killsPhase h]
      ring
    unfold z A
    rw [derivativeQuotient h.toDerives (derivativeIP h (e i) eo) (derivativeIP h (e i) (e i)),
      add_sub_add_left_eq_sub]
  change δ (∏ i, z i) = 0
  rw [derivativeProduct h.toDerives univ (fun i => q (σ i) - q i) z f,
    sum_sub_distrib,Equiv.sum_comp σ q,sub_self,zero_mul]

theorem bargmann_algebraic (ne : d ≠ 3) (v : ι → Vec d) (hv : ∀ i, line (v i) ∈ fidLines d)
    (σ : Equiv.Perm ι) : Algebraic (∏ i, (ip (v i) (v (σ i)) / ip (v i) (v i))) := by
  simpa only [cycles,A_zero] using cycles_algebraic ne v hv σ (fun _ => 0)

end
end WH10.Alg

#print axioms WH10.Alg.cycles_invariant
#print axioms WH10.Alg.cycles_algebraic
#print axioms WH10.Alg.bargmann_algebraic

end

-- Source WH10Distance
section

/-! The operator norm distance between unit projectors equals the square
root of loss. This gives a dimension-independent upper bound. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x y z : Vec d}

theorem ipLeft (p q r : Vec d) (a b : ℂ) :
    ip (a • p + b • q) r = conj a * ip p r + conj b * ip q r := by
  simpa only [A_zero] using A_left p q r a b 0

theorem ipRight (p q r : Vec d) (a b : ℂ) :
    ip p (a • q + b • r) = a * ip p q + b * ip p r := by
  simpa only [A_zero] using A_right p q r a b 0

theorem unitMass (ux : ip x x = 1) : mass x = 1 := by
  apply ofReal_injective
  rw [mass_ip, ux, ofReal_one]

theorem cauchy (x y : Vec d) : normSq (ip x y) ≤ mass x * mass y := by
  by_cases z : x = 0
  · simp [ip,z,mass]
  have pos := lt_of_le_of_ne (mass_nn x) (Ne.symm (mt (mass_eq_zero x).mp z))
  let v := (mass x : ℂ) • y + (-ip x y) • x
  have e : mass v = mass x * (mass x * mass y - normSq (ip x y)) := by
    apply ofReal_injective
    unfold v
    rw [mass_ip,ipLeft,ipRight,ipRight,ip_flip x y,← mass_ip x,← mass_ip y]
    simp only [map_neg,conj_ofReal,ofReal_mul,ofReal_sub,normSq_eq_conj_mul_self]
    ring
  have nn := mass_nn v
  rw [e] at nn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn pos)

def perp (x y : Vec d) := (1:ℂ) • y + (-ip x y) • x

theorem perpIP (ux : ip x x = 1) (y z : Vec d) :
    ip (perp x y) (perp x z) = ip y z - conj (ip x y) * ip x z := by
  unfold perp
  rw [ipLeft,ipRight,ipRight,ux,ip_flip x y,map_one,map_neg]
  ring

theorem perpMass (ux : ip x x = 1) (uy : ip y y = 1) : mass (perp x y) = loss x y := by
  apply ofReal_injective
  rw [mass_ip,perpIP ux,uy,loss,ofReal_sub,ofReal_one,normSq_eq_conj_mul_self]

def diffOp (x y z : Vec d) := ip x z • x + (-ip y z) • y

theorem diffMass (ux : ip x x = 1) (uy : ip y y = 1) (z : Vec d) :
    mass (diffOp x y z) = loss x y * normSq (ip x z) + normSq (ip (perp x y) (perp x z)) := by
  apply ofReal_injective
  rw [mass_ip,diffOp,ipLeft,ipRight,ipRight,ux,uy,ip_flip x y,perpIP ux]
  simp only [loss,ofReal_add,ofReal_mul,ofReal_sub,ofReal_one,
    normSq_eq_conj_mul_self,map_neg,map_sub,map_mul,starRingEnd_self_apply]
  ring

theorem diffBound (ux : ip x x = 1) (uy : ip y y = 1) (uz : ip z z = 1) :
    mass (diffOp x y z) ≤ loss x y := by
  have q := cauchy (perp x y) (perp x z)
  rw [perpMass ux uy,perpMass ux uz] at q
  rw [diffMass ux uy]
  unfold loss at *
  linarith

theorem diffAttained (ux : ip x x = 1) (uy : ip y y = 1) :
    mass (diffOp x y x) = loss x y := by
  rw [diffMass ux uy,perpIP ux,ip_flip x y,ux]
  simp

/-- The probability discrepancy of a unit test vector never exceeds
the operator norm distance of the two rank-one projectors. -/
theorem probabilityBound (ux : ip x x = 1) (uy : ip y y = 1) (uz : ip z z = 1) :
    (normSq (ip x z) - normSq (ip y z))^2 ≤ loss x y := by
  have e : ip (diffOp x y z) z = ↑(normSq (ip x z) - normSq (ip y z)) := by
    rw [diffOp,ipLeft,map_neg,ofReal_sub,normSq_eq_conj_mul_self,normSq_eq_conj_mul_self]
    ring
  have q := cauchy (diffOp x y z) z
  rw [e,normSq_ofReal,← sq,unitMass uz,mul_one] at q
  exact q.trans (diffBound ux uy uz)

theorem powerBound (ux : ip x x = 1) (uy : ip y y = 1) (i : Label d) :
    (normSq (A x x i) - normSq (A y y i))^2 ≤ 4 * loss x y := by
  have a := probabilityBound ux uy (orb_unit ux i)
  have b := probabilityBound (orb_unit ux i) (orb_unit uy i) uy
  rw [ip_flip y,ip_flip y,normSq_conj,normSq_conj,loss,shift,sub_self,sub_self,
    mul_zero,χzero,one_mul,A_zero] at b
  unfold A loss at *
  nlinarith only [a,b,sq_nonneg
    (normSq (ip x (orb x i)) - 2*normSq (ip y (orb x i)) + normSq (ip y (orb y i)))]

theorem Fid.forward (h : Fid x) (uy : ip y y = 1) :
    ‖errorVec y‖^2 ≤ 4 * loss x y := by
  have e : 0 ≤ 4 * loss x y := mul_nonneg (by norm_num) (loss_nonneg h.unit uy)
  suffices q : ‖errorVec y‖ ≤ Real.sqrt (4 * loss x y) by
    exact (pow_le_pow_left₀ (norm_nonneg _) q 2).trans_eq (Real.sq_sqrt e)
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) e, sq_abs,errorVec,← h.power,sub_sq_comm]
  exact powerBound h.unit uy i

end
end WH10

#print axioms WH10.diffBound
#print axioms WH10.diffAttained
#print axioms WH10.probabilityBound
#print axioms WH10.Fid.forward

end

-- Source WH10Separation
section

/-! A genuinely projective local uniqueness statement for approximate
points. The constants are qualitative and may depend on the dimension. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x y z : Vec d}

theorem massSum (x y : Vec d) :
    mass (x+y) = mass x + mass y + 2*(ip x y).re := by
  have e := ipLeft x y ((1:ℂ) • x + (1:ℂ) • y) 1 1
  rw [ipRight x,ipRight y,ip_flip x y,← mass_ip x,← mass_ip y] at e
  simp only [one_smul,map_one,one_mul,← mass_ip] at e
  have a := congrArg Complex.re e
  simp only [ofReal_re,add_re,conj_re] at a
  linarith

theorem sqrtMassTriangle (x y : Vec d) :
    Real.sqrt (mass (x+y)) ≤ Real.sqrt (mass x) + Real.sqrt (mass y) := by
  have c := cauchy x y
  have e : (ip x y).re ≤ Real.sqrt (mass x) * Real.sqrt (mass y) := by
    rw [← Real.sqrt_mul (mass_nn _)]
    exact (re_le_norm _).trans (by rw [Complex.norm_def]; exact Real.sqrt_le_sqrt c)
  rw [Real.sqrt_le_iff,massSum,add_sq,Real.sq_sqrt (mass_nn _),Real.sq_sqrt (mass_nn _)]
  exact ⟨by positivity,by linarith⟩

theorem loss_comm (x y : Vec d) : loss x y = loss y x := by
  rw [loss,loss,ip_flip x y,normSq_conj]

theorem sqrtLossTriangle (ux : ip x x = 1) (uy : ip y y = 1) (uz : ip z z = 1) :
    Real.sqrt (loss x z) ≤ Real.sqrt (loss x y) + Real.sqrt (loss y z) := by
  have e : diffOp x z x = diffOp x y x + diffOp y z x := by
    simp [diffOp,add_assoc]
  rw [← diffAttained ux uz,e]
  exact (sqrtMassTriangle _ _).trans
    (add_le_add (Real.sqrt_le_sqrt (diffBound ux uy ux))
      (Real.sqrt_le_sqrt (diffBound uy uz ux)))

theorem lossOnLines {a b : Vec d} (ux : ip x x = 1) (uy : ip y y = 1)
    (ua : ip a a = 1) (ub : ip b b = 1) (x' : line a = line x) (y' : line b = line y) :
    loss a b = loss x y := by
  obtain ⟨r,hr,nr⟩ := unitFactor ux ua x'.symm
  obtain ⟨s,hs,ns⟩ := unitFactor uy ub y'.symm
  rw [loss,loss,← hr,← hs,ip_scale,normSq_mul,normSq_mul,normSq_conj,nr,ns,one_mul,one_mul]

theorem separated (d : ℕ) [NeZero d] (ne : d ≠ 3) (ex : ∃ v : Vec d, Fid v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Vec d, Fid x → Fid y → line x ≠ line y →
      δ ≤ Real.sqrt (loss x y) := by
  classical
  let S := fidLines d
  letI : Fintype S := (finiteFiducialLines d ne).fintype
  obtain ⟨v,hv⟩ := ex
  let i : S := ⟨line v,⟨v,hv,rfl⟩⟩
  have reps (L : S) : ∃ x, Fid x ∧ line x = L.val := L.property
  choose r f lines using reps
  let score (p : S × S) := if p.1 = p.2 then (1:ℝ) else Real.sqrt (loss (r p.1) (r p.2))
  have pos (p : S × S) : 0 < score p := by
    unfold score
    split
    · exact zero_lt_one
    next neq =>
      apply Real.sqrt_pos.mpr
      refine lt_of_le_of_ne (loss_nonneg (f _).unit (f _).unit) ?_
      intro h
      have e := (loss_zero_iff (f _).unit (f _).unit).mp h.symm
      rw [lines,lines] at e
      exact neq (Subtype.ext e)
  obtain ⟨p,_,le⟩ := univ.exists_min_image score ⟨(i,i),mem_univ _⟩
  refine ⟨score p,pos p,?_⟩
  intro x y hx hy neq
  let a : S := ⟨line x,⟨x,hx,rfl⟩⟩
  let b : S := ⟨line y,⟨y,hy,rfl⟩⟩
  have ab : a ≠ b := fun e => neq (congrArg Subtype.val e)
  have e := le (a,b) (mem_univ _)
  have l := lossOnLines hx.unit hy.unit (f a).unit (f b).unit (lines a) (lines b)
  simpa only [score,if_neg ab,l] using e

/-- Sufficiently small error singles out one and only one line among all
exact solutions satisfying the lower error bound. -/
theorem uniqueNear (d : ℕ) [NeZero d] (ne : d ≠ 3) (ex : ∃ v : Vec d, Fid v) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ y : Vec d, ip y y = 1 → ‖errorVec y‖ < η →
      ∃ x, Fid x ∧ (∀ w, Fid w → loss x y ≤ loss w y) ∧
        c*loss x y ≤ ‖errorVec y‖ ∧ ‖errorVec y‖^2 ≤ 4*loss x y ∧
        ∀ w, Fid w → c*loss w y ≤ ‖errorVec y‖ → line x = line w := by
  obtain ⟨c,cp,bound⟩ := closestBound d ne ex
  obtain ⟨δ,dp,sep⟩ := separated d ne ex
  refine ⟨c,c*(δ/2)^2,cp,by positivity,?_⟩
  intro y uy low
  obtain ⟨x,hx,best,le,_⟩ := bound y uy
  refine ⟨x,hx,best,le,hx.forward uy,?_⟩
  intro w hw lw
  by_contra neq
  have small (z) (l : c*loss z y ≤ ‖errorVec y‖) : Real.sqrt (loss z y) < δ/2 :=
    (Real.sqrt_lt' (by positivity)).mpr (lt_of_mul_lt_mul_left
      (l.trans_lt low) cp.le)
  have sep' := (sep x w hx hw neq).trans (sqrtLossTriangle hx.unit uy hw.unit)
  rw [loss_comm y w] at sep'
  linarith [small x le,small w lw]

end
end WH10

#print axioms WH10.sqrtLossTriangle
#print axioms WH10.separated
#print axioms WH10.uniqueNear

end

-- Source WH10Normal
section

/-! A stronger normality theorem than needed for isolation. The whole
quadratic residual on the tangent kernel is orthogonal to the image of the
linear part. The pure cubic uses just a bilinear Fourier pairing. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x z b : Vec d}

theorem transposeDFT (h p : Label d → ℂ) :
    (∑ i, h i * dft ker p i) = ∑ j, dft ker h (-j) * p j := by
  simp only [dft,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [(fourier d).toKernel.negFirst,(fourier d).toKernel.swap j i,
    starRingEnd_self_apply]
  ring

theorem Fid.crossRev (h : Fid x) (t : Tangent x z) (u v : Vec d)
    (hu : ip x u = 0) (i : Label d) :
    H x u i * H x v (-i) = ((d:ℂ)+1)*(A x u i * conj (A v x i)) := by
  by_cases e : i = 0
  · simp [e,H,mixed,A_zero,hu]
  have n := (h.raw t.horiz t.unit).unit e
  rw [ofReal_natCast] at n
  simp only [H,mixed,rev,ofReal_natCast]
  calc
    _ = (((d:ℂ)+1)*(A x x i * conj (A x x i))) *
      (((d:ℂ)+1)*(A x u i * conj (A v x i))) := by ring
    _ = _ := by rw [n,one_mul]

theorem Fid.mixedHarmonic (h : Fid x) (t : Tangent x z) (o : ip x b = 0)
    (i : Label d) : dft ker (fun j => H x z j * H x b j) i = -(H x z i * H x b (-i)) := by
  have m : Moments d ker (H x z) (M x z) := (h.raw t.horiz t.unit).moments t.lin
  have e (j : Label d) : H x z j * H x b j = (-((d:ℂ)+1)) *
      (A x b j * conj (A z x j)) := by
    rw [neg_mul,← h.crossRev t b z o j,m.odd]
    ring
  simp_rw [e]
  rw [dft_const_mul,mixedFourier,h.crossRev t z b t.horiz,neg_mul]

theorem Fid.pureCubic (h : Fid x) (t : Tangent x z) (o : ip x b = 0) :
    (∑ i, (H x z i)^2 * H x b i) = 0 := by
  have m : Moments d ker (H x z) (M x z) := (h.raw t.horiz t.unit).moments t.lin
  have a := transposeDFT (H x z) (fun j => H x z j * H x b j)
  simp only [h.mixedHarmonic t o,m.Fh,neg_neg,mul_neg,sum_neg_distrib,
    ← mul_assoc,← sq] at a
  have e := Equiv.sum_comp (Equiv.neg (Label d)) (fun i => (H x z i)^2 * H x b i)
  simp only [Equiv.neg_apply,m.odd,neg_sq] at e
  rw [e] at a
  exact CharZero.neg_eq_self_iff.mp a

theorem Fid.conjCubic (h : Fid x) (t : Tangent x z) (b : Vec d) :
    (∑ i, (H x z i)^2 * conj (H x b i)) = 0 := by
  have p := h.vanish b x z z t.horiz t.horiz
  have e (i : Label d) : (H x z (-i))^2 * conj (H x b (-i)) =
      ((d:ℂ)+1)^2 * (A b x i * A x x i * conj (A z x i * A z x i)) := by
    by_cases q : i = 0
    · simp [q,H,mixed,A_zero,t.horiz,flip_zero t.horiz]
    have n := (h.raw t.horiz t.unit).unit q
    rw [ofReal_natCast] at n
    simp only [H,mixed,rev,ofReal_natCast,map_mul,map_add,map_natCast,map_one,
      starRingEnd_self_apply]
    calc
      _ = (((d:ℂ)+1)*(A x x i * conj (A x x i))) *
          (((d:ℂ)+1)^2 * (A b x i * A x x i * (conj (A z x i) * conj (A z x i)))) := by ring
      _ = _ := by rw [n,one_mul]
  rw [← Equiv.sum_comp (Equiv.neg (Label d))]
  simp only [Equiv.neg_apply,e,← mul_sum,p,mul_zero]

theorem Fid.realCubic (h : Fid x) (t : Tangent x z) (o : ip x b = 0) :
    (∑ i, ((H x z i)^2).re * (H x b i).re) = 0 := by
  have p := congrArg Complex.re (h.pureCubic t o)
  have q := congrArg Complex.re (h.conjCubic t b)
  simp only [re_sum,mul_re,conj_re,conj_im,mul_neg,sub_neg_eq_add,
    sum_sub_distrib,sum_add_distrib,zero_re] at p q
  linarith

end
end WH10

#print axioms WH10.Fid.mixedHarmonic
#print axioms WH10.Fid.pureCubic
#print axioms WH10.Fid.conjCubic
#print axioms WH10.Fid.realCubic

end

-- Source WH10Pythagoras
section

/-! Exact Pythagorean identity for the physical second-order correction. -/

namespace WH10
open Finset Complex Audit09
open scoped ComplexConjugate
noncomputable section

variable {d : ℕ} [NeZero d] {x z b : Vec d}

def qCoeff (x z : Vec d) (i : Label d) : ℝ :=
  (M x z i).re - 1 + 2*(H x z i).im^2

def LCoeff (x b : Vec d) (i : Label d) : ℝ := ((d:ℝ)+1)*Lin x b i

theorem qFormula (x z : Vec d) (i : Label d) :
    qCoeff x z i = T x z i - ((H x z i)^2).re := by
  simp only [qCoeff,T,test,energy,sq,mul_re]
  ring

theorem Fid.unitQuad (h : Fid x) (t : Tangent x z) (i : Label d) :
    ((d:ℝ)+1)*Quad x z i = 2*qCoeff x z i :=
  (h.raw t.horiz t.unit).quadratic t.lin i

theorem LFormula (x b : Vec d) (i : Label d) :
    LCoeff x b i = 2*((H x b i).re + (H x b (-i)).re) := by
  rw [LCoeff,Lin,linearCoeff,mul_left_comm,H,realMixedSum _ _ (rev x b)]

theorem Fid.quadraticNormal (h : Fid x) (t : Tangent x z) (o : ip x b = 0) :
    (∑ i, qCoeff x z i * LCoeff x b i) = 0 := by
  have m : Moments d ker (H x z) (M x z) := (h.raw t.horiz t.unit).moments t.lin
  have aux := Equiv.sum_comp (Equiv.neg (Label d))
    (fun i => ((H x z i)^2).re * (H x b i).re)
  simp only [Equiv.neg_apply,m.odd,neg_sq,h.realCubic t o] at aux
  have p : (∑ i, ((H x z i)^2).re * LCoeff x b i) = 0 := by
    simp_rw [LFormula,mul_left_comm _ (2:ℝ),← mul_sum,mul_add,sum_add_distrib,
      h.realCubic t o,aux,add_zero,mul_zero]
  simp_rw [qFormula,sub_mul,sum_sub_distrib,p,sub_zero,LCoeff,mul_left_comm _ ((d:ℝ)+1),
    ← mul_sum,h.normal t b o,mul_zero]

theorem Fid.pythagoras (h : Fid x) (t : Tangent x z) (o : ip x b = 0) :
    (∑ i, (((d:ℝ)+1)*(Quad x z i + Lin x b i))^2) =
      4*(∑ i, qCoeff x z i ^ 2) + ∑ i, LCoeff x b i ^ 2 := by
  have e (i : Label d) : (((d:ℝ)+1)*(Quad x z i + Lin x b i))^2 =
      4*qCoeff x z i ^ 2 + 4*(qCoeff x z i * LCoeff x b i) + LCoeff x b i ^ 2 := by
    rw [mul_add,h.unitQuad t,← LCoeff]
    ring
  simp_rw [e,sum_add_distrib,← mul_sum,h.quadraticNormal t o,mul_zero,add_zero]

end
end WH10

#print axioms WH10.Fid.unitQuad
#print axioms WH10.Fid.quadraticNormal
#print axioms WH10.Fid.pythagoras

end
