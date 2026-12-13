module
public import Padded
@[expose] public section

/-!
# The two-domination extremum for triangle-distinct graphs

The first two theorems pin down the exponent 2/3, not the leading constant.
The remaining three hold for general finite simple graphs. In particular the
last theorem treats only the stated range of Written on the Wall II 384b.
-/

namespace TriangleDistinctExtremal
open SimpleGraph

/-- For a graph whose vertices have pairwise distinct triangle counts,
the cube of its two-domination number is at most 125 times its squared order. -/
theorem triangle_distinct_upper {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hi : Function.Injective G.numTrianglesAtVertex) :
    (G.kDominationNumber 2)^3 ≤ 125 * (Fintype.card V)^2 :=
  TriangleSpectrum.triangle_distinct_upper G hi

/-- The matching order of growth holds even under connectivity and at every
integer order at least 1621, not just on a subsequence. -/
theorem triangle_distinct_lower (n : ℕ) (hn : 1621 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), Fintype.card V = n ∧ G.Connected ∧
      Function.Injective G.numTrianglesAtVertex ∧ n^2 ≤ 625 * (G.kDominationNumber 2)^3 :=
  TriangleSpectrum.triangle_distinct_lower n hn

/-- For any triangle spectrum T, the cube of the positive part of
γ₂+|T|−n is at most 125|T|². Subtraction here is natural-number subtraction. -/
theorem defect_cube {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let T := Finset.univ.image G.numTrianglesAtVertex
    (G.kDominationNumber 2 + T.card - Fintype.card V)^3 ≤ 125*T.card^2 :=
  TriangleSpectrum.defect_cube G

/-- An explicit uniform linear inequality in the size of the triangle spectrum. -/
theorem linear_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let T := Finset.univ.image G.numTrianglesAtVertex
    8 * G.kDominationNumber 2 + 5 * T.card ≤ 8 * Fintype.card V + 63 :=
  TriangleSpectrum.spectrum_bound G

/-- The exact floor inequality of Written on the Wall II 384b, with a
large-spectrum hypothesis. The unrestricted conjecture is not asserted. -/
theorem large_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let T := Finset.univ.image G.numTrianglesAtVertex
    (60 ≤ T.card ∨ (56 ≤ T.card ∧ 2 ∣ T.card)) →
      (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card V : ℝ) - T.card / 2⌋ :=
  TriangleSpectrum.large_spectrum G

end TriangleDistinctExtremal
